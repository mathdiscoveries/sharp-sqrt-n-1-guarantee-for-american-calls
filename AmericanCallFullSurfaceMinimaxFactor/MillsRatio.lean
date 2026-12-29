/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.PolynomialExp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The inverse Mills ratio of the normal law

With `bell x = exp (-x ^ 2 / 2)` and `bellInt x` its integral over `(-∞, x]`, the inverse Mills
ratio is `mills = bell / bellInt`. This file proves that `x + mills x` is positive, that `mills` is
convex, and the inequality `mills_budget`, which becomes the budget of the strike curve in
`Curve.lean`.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory Filter Topology Set

/-- The normal density without its constant factor. -/
def bell (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)

/-- The integral of `bell` over `(-∞, x]`. -/
def bellInt (x : ℝ) : ℝ := ∫ t in Iic x, bell t

/-- The inverse Mills ratio. -/
def mills (x : ℝ) : ℝ := bell x / bellInt x

theorem bell_pos (x : ℝ) : 0 < bell x := Real.exp_pos _

theorem bell_neg (x : ℝ) : bell (-x) = bell x := by simp [bell]

theorem continuous_bell : Continuous bell := by unfold bell; fun_prop

theorem integrable_bell : Integrable bell := by
  refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr (ae_of_all _ fun x => ?_)
  simp only [bell]; congr 1; ring

theorem hasDerivAt_bell (x : ℝ) : HasDerivAt bell (-x * bell x) x := by
  have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
    refine ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv ?_
    push_cast; ring
  refine h.exp.congr_deriv ?_
  simp only [bell]; ring

theorem bellInt_pos (x : ℝ) : 0 < bellInt x := by
  rw [bellInt, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun t => (bell_pos t).le) integrable_bell.integrableOn]
  have : Function.support bell = univ := by
    ext t; simp [(bell_pos t).ne']
  rw [this, univ_inter]; simp

theorem hasDerivAt_bellInt (x : ℝ) : HasDerivAt bellInt (bell x) x := by
  have h : bellInt = fun x => (∫ t in Iic (0 : ℝ), bell t) + ∫ t in (0 : ℝ)..x, bell t := by
    funext x
    rw [← intervalIntegral.integral_Iic_sub_Iic integrable_bell.integrableOn
      integrable_bell.integrableOn, bellInt]
    ring
  rw [h]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_bell.intervalIntegrable _ _)
    continuous_bell.stronglyMeasurable.stronglyMeasurableAtFilter
    continuous_bell.continuousAt).const_add _

theorem bell_le_exp (x : ℝ) : bell x ≤ Real.exp (x + 1 / 2) :=
  Real.exp_le_exp.2 (by nlinarith [sq_nonneg (x + 1)])

theorem bellInt_le_exp (x : ℝ) : bellInt x ≤ Real.exp (x + 1 / 2) := by
  have he : ∀ t : ℝ, Real.exp (t + 1 / 2) = Real.exp (1 / 2) * Real.exp t := fun t => by
    rw [add_comm, Real.exp_add]
  calc bellInt x ≤ ∫ t in Iic x, Real.exp (1 / 2) * Real.exp t :=
        setIntegral_mono integrable_bell.integrableOn
          ((integrableOn_exp_Iic x).const_mul _) fun t => (bell_le_exp t).trans (he t).le
    _ = _ := by rw [integral_const_mul, integral_exp_Iic, he]

/-- The boundary terms of the positivity chain vanish at `-∞`. -/
theorem tendsto_pow_mul_atBot {f : ℝ → ℝ} (h0 : ∀ x, 0 < f x)
    (h1 : ∀ x, f x ≤ Real.exp (x + 1 / 2)) (n : ℕ) :
    Tendsto (fun x => x ^ n * f x) atBot (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => Real.exp (1 / 2) * ((-x) ^ n * Real.exp (-(-x)))) atBot
      (𝓝 (Real.exp (1 / 2) * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp tendsto_neg_atBot_atTop).const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_le_atBot 0] with x hx
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hx, abs_of_pos (h0 x)]
  calc (-x) ^ n * f x ≤ (-x) ^ n * Real.exp (x + 1 / 2) :=
        mul_le_mul_of_nonneg_left (h1 x) (pow_nonneg (by linarith) n)
    _ = _ := by rw [Real.exp_add, neg_neg]; ring

/-- The step of the positivity chain: an increasing function that vanishes at `-∞` is positive. -/
theorem pos_of_deriv_pos_of_tendsto {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hp : ∀ x, 0 < f' x) (ht : Tendsto f atBot (𝓝 0)) (x : ℝ) : 0 < f x := by
  have hm : StrictMono f := strictMono_of_deriv_pos fun x => by rw [(hd x).deriv]; exact hp x
  exact (hm.monotone.le_of_tendsto ht (x - 1)).trans_lt (hm (by linarith))

theorem millsChain_one (x : ℝ) : 0 < x * bellInt x + bell x := by
  refine pos_of_deriv_pos_of_tendsto (f := fun x => x * bellInt x + bell x) (f' := bellInt)
    (fun x => ?_) bellInt_pos ?_ x
  · refine (((hasDerivAt_id x).mul (hasDerivAt_bellInt x)).add (hasDerivAt_bell x)).congr_deriv ?_
    simp
  · have h1 := tendsto_pow_mul_atBot bellInt_pos bellInt_le_exp 1
    have h2 := tendsto_pow_mul_atBot bell_pos bell_le_exp 0
    simpa using h1.add h2

theorem millsChain_two (x : ℝ) : 0 < (x ^ 2 + 1) * bellInt x + x * bell x := by
  refine pos_of_deriv_pos_of_tendsto (f := fun x => (x ^ 2 + 1) * bellInt x + x * bell x)
    (f' := fun x => 2 * (x * bellInt x + bell x)) (fun x => ?_)
    (fun x => mul_pos two_pos (millsChain_one x)) ?_ x
  · refine ((((hasDerivAt_pow 2 x).add_const 1).mul (hasDerivAt_bellInt x)).add
      ((hasDerivAt_id x).mul (hasDerivAt_bell x))).congr_deriv ?_
    push_cast; simp only [id]; ring
  · have h1 := tendsto_pow_mul_atBot bellInt_pos bellInt_le_exp 2
    have h0 := tendsto_pow_mul_atBot bellInt_pos bellInt_le_exp 0
    have h2 := tendsto_pow_mul_atBot bell_pos bell_le_exp 1
    have := (h1.add h0).add h2
    simp only [add_zero] at this
    refine this.congr fun x => ?_
    ring

theorem millsChain_three (x : ℝ) : 0 < bellInt x ^ 2 - x * bell x * bellInt x - bell x ^ 2 := by
  refine pos_of_deriv_pos_of_tendsto
    (f := fun x => bellInt x ^ 2 - x * bell x * bellInt x - bell x ^ 2)
    (f' := fun x => bell x * ((x ^ 2 + 1) * bellInt x + x * bell x)) (fun x => ?_)
    (fun x => mul_pos (bell_pos x) (millsChain_two x)) ?_ x
  · refine ((((hasDerivAt_bellInt x).pow 2).sub (((hasDerivAt_id x).mul (hasDerivAt_bell x)).mul
      (hasDerivAt_bellInt x))).sub ((hasDerivAt_bell x).pow 2)).congr_deriv ?_
    push_cast; simp only [id, Pi.mul_apply]; ring
  · have h0 := tendsto_pow_mul_atBot bellInt_pos bellInt_le_exp 0
    have h1 := tendsto_pow_mul_atBot bell_pos bell_le_exp 1
    have h2 := tendsto_pow_mul_atBot bell_pos bell_le_exp 0
    have := ((h0.mul h0).sub (h1.mul h0)).sub (h2.mul h2)
    simp only [mul_zero, sub_zero] at this
    refine this.congr fun x => ?_
    ring

theorem mills_pos (x : ℝ) : 0 < mills x := div_pos (bell_pos x) (bellInt_pos x)

theorem mills_mul (x : ℝ) : mills x * bellInt x = bell x := div_mul_cancel₀ _ (bellInt_pos x).ne'

theorem add_mills_pos (x : ℝ) : 0 < x + mills x := by
  have h := bellInt_pos x
  have h1 := millsChain_one x
  rw [← mills_mul x, ← add_mul] at h1
  exact pos_of_mul_pos_left h1 h.le

theorem mills_mul_lt_one (x : ℝ) : mills x * (x + mills x) < 1 := by
  have h := bellInt_pos x
  have h1 := millsChain_three x
  rw [← mills_mul x] at h1
  have h2 : 0 < (1 - mills x * (x + mills x)) * bellInt x ^ 2 := by
    refine h1.trans_eq ?_; ring
  have := pos_of_mul_pos_left h2 (sq_nonneg _)
  linarith

theorem hasDerivAt_mills (x : ℝ) : HasDerivAt mills (-(mills x * (x + mills x))) x := by
  have h := bellInt_pos x
  refine ((hasDerivAt_bell x).div (hasDerivAt_bellInt x) h.ne').congr_deriv ?_
  simp only [mills]; field_simp; ring

/-- The sign of the second derivative of `mills`. If it were negative at `s`, then
`bell (s + r) / (mills s * (1 - g r)) - bellInt (s + r)`, with `g = s + mills s`, would increase
strictly on `(-∞, 0]` from its limit `0` to its value `0`. -/
theorem mills_convexity (s : ℝ) : 0 ≤ (s + mills s) ^ 2 + mills s * (s + mills s) - 1 := by
  by_contra hQ
  rw [not_le] at hQ
  set h := mills s with hh
  set g := s + h with hg
  have hh0 : 0 < h := mills_pos s
  have hg0 : 0 < g := add_mills_pos s
  have hhg : h * g < 1 := mills_mul_lt_one s
  have hL : ∀ r ≤ 0, 1 ≤ 1 - g * r := fun r hr => by nlinarith
  let f : ℝ → ℝ := fun r => bell (s + r) / (h * (1 - g * r)) - bellInt (s + r)
  have hd : ∀ r ≤ 0, HasDerivAt f (bell (s + r) / (h * (1 - g * r) ^ 2) *
      (r * ((g ^ 2 + h * g - 1) + r * (g * (1 - h * g))))) r := fun r hr => by
    have hL0 : 1 - g * r ≠ 0 := (zero_lt_one.trans_le (hL r hr)).ne'
    have e1 : HasDerivAt (fun r => s + r) 1 r := (hasDerivAt_id r).const_add s
    have e2 : HasDerivAt (fun r => h * (1 - g * r)) (h * (-(g * 1))) r :=
      (((hasDerivAt_id r).const_mul g).const_sub 1).const_mul h
    have e3 := (((hasDerivAt_bell (s + r)).comp r e1).div e2 (mul_ne_zero hh0.ne' hL0)).sub
      ((hasDerivAt_bellInt (s + r)).comp r e1)
    refine e3.congr_deriv ?_
    have hs : s = g - h := by rw [hg]; ring
    simp only [Function.comp]
    generalize bell (s + r) = B
    rw [hs]
    field_simp
    ring
  have hmono : StrictMonoOn f (Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Iic] at hr
    have hr0 : r < 0 := hr
    rw [(hd r hr0.le).deriv]
    refine mul_pos (div_pos (bell_pos _) (mul_pos hh0 (pow_pos
      (zero_lt_one.trans_le (hL r hr0.le)) 2))) (mul_pos_of_neg_of_neg hr0 ?_)
    have : 0 < g * (1 - h * g) := mul_pos hg0 (by linarith)
    nlinarith
  have hf0 : f 0 = 0 := by
    have := bellInt_pos s
    have := bell_pos s
    simp only [f, add_zero, mul_zero, sub_zero, mul_one, hh, mills]
    field_simp; ring
  have ht : Tendsto f atBot (𝓝 0) := by
    have a1 : Tendsto (fun r : ℝ => s + r) atBot atBot :=
      tendsto_atBot_add_const_left _ _ tendsto_id
    have b1 := (tendsto_pow_mul_atBot bell_pos bell_le_exp 0).comp a1
    have b2 := (tendsto_pow_mul_atBot bellInt_pos bellInt_le_exp 0).comp a1
    simp only [pow_zero, one_mul, Function.comp_def] at b1 b2
    have b3 : Tendsto (fun r => bell (s + r) / (h * (1 - g * r))) atBot (𝓝 0) := by
      have b4 := b1.div_const h
      rw [zero_div] at b4
      refine squeeze_zero' ?_ ?_ b4
      · filter_upwards [eventually_le_atBot 0] with r hr
        have := hL r hr
        have := bell_pos (s + r)
        positivity
      · filter_upwards [eventually_le_atBot 0] with r hr
        exact div_le_div_of_nonneg_left (bell_pos _).le hh0
          (le_mul_of_one_le_right hh0.le (hL r hr))
    simpa using b3.sub b2
  have hm1 : f (-1) < 0 := by
    rw [← hf0]; exact hmono (by simp) (by simp) (by norm_num)
  have hm2 : 0 ≤ f (-1) := by
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_lt_atBot (-1)] with r hr
    exact (hmono (by simp only [mem_Iic]; linarith) (by simp) hr).le
  linarith

/-- The tangent line inequality for `mills`, which holds because `mills` is convex. -/
theorem mills_tangent (s r : ℝ) : mills s * (1 - (s + mills s) * r) ≤ mills (s + r) := by
  have hd1 : deriv mills = fun x => -(mills x * (x + mills x)) := by
    funext x; exact (hasDerivAt_mills x).deriv
  have hd2 : ∀ x, HasDerivAt (deriv mills)
      (mills x * ((x + mills x) ^ 2 + mills x * (x + mills x) - 1)) x := fun x => by
    rw [hd1]
    refine ((hasDerivAt_mills x).mul
      ((hasDerivAt_id x).add (hasDerivAt_mills x))).neg.congr_deriv ?_
    simp only [id, Pi.add_apply]; ring
  have hc : ConvexOn ℝ univ mills := by
    refine convexOn_univ_of_deriv2_nonneg (fun x => (hasDerivAt_mills x).differentiableAt)
      (fun x => (hd2 x).differentiableAt) fun x => ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp, (hd2 x).deriv]
    exact mul_nonneg (mills_pos x).le (mills_convexity x)
  have e : mills s * (1 - (s + mills s) * r) = mills s + -(mills s * (s + mills s)) * r := by ring
  rw [e]
  rcases lt_trichotomy r 0 with h | rfl | h
  · have := hc.slope_le_of_hasDerivAt (mem_univ (s + r)) (mem_univ s) (by linarith)
      (hasDerivAt_mills s)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hc.le_slope_of_hasDerivAt (mem_univ s) (mem_univ (s + r)) (by linarith)
      (hasDerivAt_mills s)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith

/-- The budget in the variables of the normal law: `w` is the square root of the variance time and
`r` is the log price minus the log strike, divided by `w`. It may be negative. -/
theorem mills_budget (s r : ℝ) {w : ℝ} (hw : 0 < w) :
    mills s * (1 + (s + mills s) * (1 - Real.exp (-(w * r))) / w) * bellInt (s - max r 0) ≤
      bell (s - r) := by
  have h1 : 1 + (s + mills s) * (1 - Real.exp (-(w * r))) / w ≤ 1 - (s + mills s) * -r := by
    have h2 : (1 - Real.exp (-(w * r))) / w ≤ r := by
      rw [div_le_iff₀ hw]; linarith [Real.add_one_le_exp (-(w * r))]
    have := mul_le_mul_of_nonneg_left h2 (add_mills_pos s).le
    rw [mul_div_assoc]; linarith
  have h3 := (mul_le_mul_of_nonneg_left h1 (mills_pos s).le).trans (mills_tangent s (-r))
  rw [← sub_eq_add_neg] at h3
  refine (mul_le_mul_of_nonneg_right h3 (bellInt_pos _).le).trans ?_
  rw [← mills_mul (s - r)]
  refine mul_le_mul_of_nonneg_left ?_ (mills_pos _).le
  exact setIntegral_mono_set integrable_bell.integrableOn (ae_of_all _ fun t => (bell_pos t).le)
    (Iic_subset_Iic.2 (by linarith [le_max_left r 0])).eventuallyLE

end AmericanCallFullSurfaceMinimaxFactor
