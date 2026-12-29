/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.LatticeLaw
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The lattice walk close to the normal law

Fix the laziness `0 < ϖ < 1` and let the mesh `δ` tend to zero, with variance time
`v = n * (ϖ * δ ^ 2)`. There are two limit theorems.

* `latticeLaw_local_limit`: for `v` in a compact subset of the positive numbers and lattice points
  `i * δ` in a bounded set, the mass at `i` after `n` steps is `δ * logDensity v (i * δ)`, with an
  error that is at most a small multiple of `δ`, uniformly.
* `latticeLaw_charFun`: if the variance times tend to `v`, the characteristic function of the scaled
  position tends to that of the normal law with mean `-v / 2` and variance `v`.

The first proof writes the mass as a Fourier integral over `[-π, π]`. After scaling by `√n`, it
tends to a Gaussian integral. The second uses the power formula for the characteristic function.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open Filter Topology MeasureTheory

/-! ## The local limit theorem -/

/-- The characteristic function `1 - ϖ * (1 - cos θ)` of one step of the symmetric lazy walk. -/
noncomputable def lazyChar (ϖ θ : ℝ) : ℝ := 1 - ϖ * (1 - Real.cos θ)

theorem continuous_lazyChar (ϖ : ℝ) : Continuous (lazyChar ϖ) := by unfold lazyChar; fun_prop

/-- The orthogonality relation at the start of the induction for the Fourier formula. -/
theorem integral_cos_int_mul (m : ℤ) :
    ∫ θ in -Real.pi..Real.pi, Real.cos (m * θ) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hm : (m : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm, integral_cos]
    simp [Real.sin_int_mul_pi]

/-- The Fourier formula for the mass at a point. The change to the symmetric walk gives the factor
`stepNorm ϖ δ ^ n * exp (-(m * δ / 2))`. -/
theorem latticeLaw_eq_integral (ϖ δ : ℝ) (n : ℕ) (m : ℤ) :
    latticeLaw ϖ δ n m = stepNorm ϖ δ ^ n * Real.exp (-(m * δ / 2)) *
      (∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos (m * θ)) / (2 * Real.pi) := by
  have hpi := Real.pi_pos
  induction n generalizing m with
  | zero =>
    simp only [latticeLaw, pow_zero, one_mul, integral_cos_int_mul]
    split_ifs with h
    · subst h; simp
    · simp
  | succ n ih =>
    have hc : ∀ j : ℤ, IntervalIntegrable (fun θ => lazyChar ϖ θ ^ n * Real.cos (j * θ)) volume
        (-Real.pi) Real.pi := fun j => by
      refine Continuous.intervalIntegrable ?_ _ _
      have := continuous_lazyChar ϖ; fun_prop
    have key : ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ (n + 1) * Real.cos (m * θ) =
        (1 - ϖ) * (∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos (m * θ)) +
        ϖ / 2 * ((∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos ((m - 1 : ℤ) * θ)) +
          ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos ((m + 1 : ℤ) * θ)) := by
      rw [← intervalIntegral.integral_add (hc _) (hc _), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
          ((hc _).const_mul _) (((hc _).add (hc _)).const_mul _)]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      push_cast
      rw [show ((m : ℝ) - 1) * θ = m * θ - θ by ring, show ((m : ℝ) + 1) * θ = m * θ + θ by ring,
        Real.cos_sub, Real.cos_add, pow_succ, lazyChar]
      ring
    have e1 : Real.exp (-(((m - 1 : ℤ) : ℝ) * δ / 2)) =
        Real.exp (-(m * δ / 2)) * Real.exp (δ / 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (-(((m + 1 : ℤ) : ℝ) * δ / 2)) =
        Real.exp (-(m * δ / 2)) * Real.exp (-(δ / 2)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e3 : Real.exp (δ / 2) * Real.exp (-(δ / 2)) = 1 := by rw [← Real.exp_add]; simp
    simp only [latticeLaw]
    rw [ih, ih, ih, key, e1, e2, upProb, downProb, stayProb]
    set A := ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos (m * θ)
    set B := ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos ((m - 1 : ℤ) * θ)
    set C := ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos ((m + 1 : ℤ) * θ)
    field_simp
    linear_combination (stepNorm ϖ δ ^ (n + 1) * ϖ * (B + C)) * e3

/-- The Gaussian bound that dominates the scaled integrands. The case `ϖ > 1 / 2`, in which
`lazyChar` takes negative values, is why the constant has a minimum. -/
theorem abs_lazyChar_le {ϖ : ℝ} (h0 : 0 < ϖ) (h1 : ϖ < 1) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    |lazyChar ϖ θ| ≤ Real.exp (-(2 * min ϖ (1 - ϖ) / Real.pi ^ 2 * θ ^ 2)) := by
  have hpi := Real.pi_pos
  have hc := Real.cos_le_one_sub_mul_cos_sq hθ
  have hc' := Real.neg_one_le_cos θ
  set X := 2 / Real.pi ^ 2 * θ ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hX2 : X ≤ 2 := by
    have : θ ^ 2 ≤ Real.pi ^ 2 :=
      sq_le_sq' (by linarith [neg_abs_le θ]) (by linarith [le_abs_self θ])
    rw [hX, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hm : 2 * min ϖ (1 - ϖ) / Real.pi ^ 2 * θ ^ 2 = min ϖ (1 - ϖ) * X := by rw [hX]; ring
  rw [hm]
  have h2 : 1 - min ϖ (1 - ϖ) * X ≤ Real.exp (-(min ϖ (1 - ϖ) * X)) := by
    linarith [Real.add_one_le_exp (-(min ϖ (1 - ϖ) * X))]
  refine le_trans (abs_le.2 ⟨?_, ?_⟩) h2 <;> unfold lazyChar
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_right ϖ (1 - ϖ)) hX0]
  · nlinarith [mul_le_mul_of_nonneg_right (min_le_left ϖ (1 - ϖ)) hX0]

/-- The limit of the scaled Fourier integrals. -/
theorem integral_exp_neg_mul_cos {b : ℝ} (hb : 0 < b) (a : ℝ) :
    ∫ t : ℝ, Real.exp (-(b * t ^ 2)) * Real.cos (a * t) =
      √(Real.pi / b) * Real.exp (-(a ^ 2 / (4 * b))) := by
  have h := fourierIntegral_gaussian (b := b) (by simpa using hb) a
  have h2 : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) * Complex.exp (-(a : ℂ) ^ 2 / (4 * b)) =
      ((√(Real.pi / b) * Real.exp (-(a ^ 2 / (4 * b))) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_mul, Complex.ofReal_cpow (by positivity)]
    push_cast; congr 2; ring
  rw [h2] at h
  have h3 := congrArg Complex.re h
  rw [Complex.ofReal_re] at h3
  rw [← h3]
  have hi : Integrable fun x : ℝ => Complex.exp (Complex.I * a * x) * Complex.exp (-b * x ^ 2) := by
    refine (integrable_cexp_quadratic (b := b) (by simpa using hb) (Complex.I * a) 0).congr ?_
    refine ae_of_all _ fun x => ?_
    simp only [← Complex.exp_add]; congr 1; ring
  rw [← RCLike.re_eq_complex_re, ← integral_re hi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [RCLike.re_eq_complex_re]
  rw [show -(b : ℂ) * t ^ 2 = ((-(b * t ^ 2) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Complex.re_mul_ofReal,
    show Complex.I * a * t = ((a * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, mul_comm]

/-- The function `lazyChar ϖ (t / √n) ^ n` on `(-π √n, π √n]`, continued by zero: the integrand of
the Fourier formula after scaling, without its cosine. -/
noncomputable def scaledChar (ϖ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Ioc (-(Real.pi * √n)) (Real.pi * √n)) (fun t => lazyChar ϖ (t / √n) ^ n) t

theorem sqrt_mul_integral_lazyChar (ϖ : ℝ) {n : ℕ} (hn : 0 < n) (m : ℤ) :
    √n * ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos (m * θ) =
      ∫ t, scaledChar ϖ n t * Real.cos (m / √n * t) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h := intervalIntegral.integral_comp_div (a := -(Real.pi * √n)) (b := Real.pi * √n)
    (fun θ => lazyChar ϖ θ ^ n * Real.cos (m * θ)) hs.ne'
  rw [neg_div, mul_div_cancel_right₀ _ hs.ne', smul_eq_mul] at h
  rw [← h, intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos]),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [scaledChar, Set.indicator_apply]
  split_ifs
  · rw [show (m : ℝ) / √n * t = m * (t / √n) by ring]
  · simp

theorem measurable_scaledChar (ϖ : ℝ) (n : ℕ) : Measurable (scaledChar ϖ n) :=
  (((continuous_lazyChar ϖ).measurable.comp (measurable_id.div_const _)).pow_const n).indicator
    measurableSet_Ioc

theorem abs_scaledChar_le {ϖ : ℝ} (h0 : 0 < ϖ) (h1 : ϖ < 1) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    |scaledChar ϖ n t| ≤ Real.exp (-(2 * min ϖ (1 - ϖ) / Real.pi ^ 2) * t ^ 2) := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  simp only [scaledChar, Set.indicator_apply]
  split_ifs with h
  · have ht : |t / √n| ≤ Real.pi := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact abs_le.2 ⟨h.1.le, h.2⟩
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_lazyChar_le h0 h1 ht) n).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 1
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  · simp; positivity

theorem tendsto_scaledChar (ϖ t : ℝ) :
    Tendsto (fun n => scaledChar ϖ n t) atTop (𝓝 (Real.exp (-(ϖ / 2 * t ^ 2)))) := by
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hmain : Tendsto (fun n : ℕ => (1 + -(ϖ * (1 - Real.cos (t / √n)))) ^ n) atTop
      (𝓝 (Real.exp (-(ϖ / 2 * t ^ 2)))) := by
    refine Real.tendsto_one_add_pow_exp_of_tendsto ?_
    have h1 : HasDerivAt (fun x : ℝ => Real.sin (t / 2 * x)) (t / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (t / 2)).sin
    have h3 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp hsq, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
    have h4 := ((h1.tendsto_slope_zero.comp h3).pow 2).const_mul (-(2 * ϖ))
    rw [show -(2 * ϖ) * (t / 2) ^ 2 = -(ϖ / 2 * t ^ 2) by ring] at h4
    refine h4.congr fun n => ?_
    have h5 : 1 - Real.cos (t / √n) = 2 * Real.sin (t / 2 * (√n)⁻¹) ^ 2 := by
      have := Real.cos_two_mul (t / 2 * (√n)⁻¹)
      rw [show 2 * (t / 2 * (√(n : ℝ))⁻¹) = t / √n by ring] at this
      rw [this, Real.cos_sq']; ring
    simp only [Function.comp, zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, inv_inv]
    rw [h5, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  refine hmain.congr' ?_
  filter_upwards [(hsq.const_mul_atTop Real.pi_pos).eventually_gt_atTop |t|] with n hn
  have hmem : t ∈ Set.Ioc (-(Real.pi * √(n : ℝ))) (Real.pi * √n) :=
    ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hn.le⟩
  rw [scaledChar, Set.indicator_of_mem hmem, lazyChar, ← sub_eq_add_neg]

/-- Dominated convergence in the mean. The error does not depend on the lattice point, so the
local limit theorem is uniform. -/
theorem tendsto_integral_abs_scaledChar_sub {ϖ : ℝ} (h0 : 0 < ϖ) (h1 : ϖ < 1) :
    Tendsto (fun n => ∫ t, |scaledChar ϖ n t - Real.exp (-(ϖ / 2 * t ^ 2))|) atTop (𝓝 0) := by
  set c := 2 * min ϖ (1 - ϖ) / Real.pi ^ 2 with hc
  have hc0 : 0 < c := by
    have := lt_min h0 (sub_pos.2 h1); have := Real.pi_pos; positivity
  have hb : Integrable fun t : ℝ => Real.exp (-c * t ^ 2) + Real.exp (-(ϖ / 2) * t ^ 2) :=
    (integrable_exp_neg_mul_sq hc0).add (integrable_exp_neg_mul_sq (by positivity))
  rw [show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb (ae_of_all _ fun t => ?_)
  · refine Eventually.of_forall fun n => Measurable.aestronglyMeasurable ?_
    have h : Measurable fun t : ℝ => Real.exp (-(ϖ / 2 * t ^ 2)) := by fun_prop
    exact ((measurable_scaledChar ϖ n).sub h).norm
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine ae_of_all _ fun t => ?_
    rw [Real.norm_eq_abs, abs_abs]
    refine (abs_sub _ _).trans (add_le_add (abs_scaledChar_le h0 h1 hn t) ?_)
    rw [abs_of_pos (Real.exp_pos _), neg_mul]
  · have := ((tendsto_scaledChar ϖ t).sub_const (Real.exp (-(ϖ / 2 * t ^ 2)))).abs
    rwa [sub_self, abs_zero] at this

theorem abs_sqrt_mul_integral_sub_le {ϖ : ℝ} (h0 : 0 < ϖ) (h1 : ϖ < 1) {n : ℕ} (hn : 0 < n)
    (m : ℤ) :
    |√n * (∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos (m * θ)) -
      √(2 * Real.pi / ϖ) * Real.exp (-(m ^ 2 / (2 * ϖ * n)))| ≤
      ∫ t, |scaledChar ϖ n t - Real.exp (-(ϖ / 2 * t ^ 2))| := by
  have hc0 : 0 < 2 * min ϖ (1 - ϖ) / Real.pi ^ 2 := by
    have := lt_min h0 (sub_pos.2 h1); have := Real.pi_pos; positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hG := integral_exp_neg_mul_cos (b := ϖ / 2) (by positivity) (m / √n)
  have e1 : √(Real.pi / (ϖ / 2)) * Real.exp (-((m / √n) ^ 2 / (4 * (ϖ / 2)))) =
      √(2 * Real.pi / ϖ) * Real.exp (-(m ^ 2 / (2 * ϖ * n))) := by
    rw [div_pow, Real.sq_sqrt hn'.le]; congr 2
    · field_simp
    · field_simp; ring
  have i1 : Integrable (scaledChar ϖ n) :=
    (integrable_exp_neg_mul_sq hc0).mono' (measurable_scaledChar ϖ n).aestronglyMeasurable
      (ae_of_all _ fun t => abs_scaledChar_le h0 h1 hn t)
  have i2 : Integrable fun t : ℝ => Real.exp (-(ϖ / 2 * t ^ 2)) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq (b := ϖ / 2) (by positivity)
  have hcos : ∀ a : ℝ, Continuous fun t : ℝ => Real.cos (a * t) := fun a => by fun_prop
  have hbd : ∀ a : ℝ, ∀ᵐ t : ℝ, ‖Real.cos (a * t)‖ ≤ 1 := fun a =>
    ae_of_all _ fun t => Real.abs_cos_le_one _
  rw [sqrt_mul_integral_lazyChar ϖ hn, ← e1, ← hG, ← integral_sub
    (i1.mul_bdd (hcos _).aestronglyMeasurable (hbd _))
    (i2.mul_bdd (hcos _).aestronglyMeasurable (hbd _))]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun t => abs_nonneg _) (i1.sub i2).abs (ae_of_all _ fun t => ?_))
  simp only [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
/-- The number for which `stepNorm ϖ δ ^ n` is `exp (-(v * stepRate ϖ δ))` at variance time `v`. -/
noncomputable def stepRate (ϖ δ : ℝ) : ℝ :=
  Real.log (1 + ϖ * (Real.cosh (δ / 2) - 1)) / (ϖ * δ ^ 2)

theorem stepNorm_pow_eq {ϖ δ : ℝ} (h0 : 0 < ϖ) (hδ : 0 < δ) (n : ℕ) :
    stepNorm ϖ δ ^ n = Real.exp (-(n * (ϖ * δ ^ 2) * stepRate ϖ δ)) := by
  have h : 0 < 1 + ϖ * (Real.cosh (δ / 2) - 1) := by
    nlinarith [Real.one_le_cosh (δ / 2), mul_nonneg h0.le (sub_nonneg.2 (Real.one_le_cosh (δ / 2)))]
  rw [stepRate, show (n : ℝ) * (ϖ * δ ^ 2) * (Real.log (1 + ϖ * (Real.cosh (δ / 2) - 1)) /
    (ϖ * δ ^ 2)) = n * Real.log (1 + ϖ * (Real.cosh (δ / 2) - 1)) by field_simp,
    ← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log h, stepNorm]
  congr 2; ring

/-- The limit `1 / 8` gives the term `-v / 8` in the exponent of `logDensity v`. -/
theorem tendsto_stepRate {ϖ : ℝ} (h0 : 0 < ϖ) : Tendsto (stepRate ϖ) (𝓝[≠] 0) (𝓝 (1 / 8)) := by
  have hq : Tendsto (fun δ : ℝ => (Real.cosh (δ / 2) - 1) / δ ^ 2) (𝓝[≠] 0) (𝓝 (1 / 8)) := by
    have h1 : HasDerivAt (fun x : ℝ => Real.sinh (1 / 4 * x)) (1 / 4) 0 := by
      convert! ((hasDerivAt_id (0 : ℝ)).const_mul (1 / 4)).sinh using 1
      simp
    have h2 := (h1.tendsto_slope_zero.pow 2).const_mul 2
    rw [show (2 : ℝ) * (1 / 4) ^ 2 = 1 / 8 by norm_num] at h2
    refine h2.congr fun δ => ?_
    have h4 := Real.cosh_two_mul (1 / 4 * δ)
    rw [show 2 * (1 / 4 * δ) = δ / 2 by ring, Real.cosh_sq] at h4
    simp only [zero_add, mul_zero, Real.sinh_zero, sub_zero, smul_eq_mul]
    rw [h4]; ring
  have hx : Tendsto (fun δ : ℝ => ϖ * (Real.cosh (δ / 2) - 1)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun δ : ℝ => ϖ * (Real.cosh (δ / 2) - 1) := by fun_prop
      have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have : 1 < Real.cosh (δ / 2) := Real.one_lt_cosh.2 (div_ne_zero hδ two_ne_zero)
      exact (mul_pos h0 (sub_pos.2 this)).ne'
  have hl : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_log one_ne_zero).tendsto_slope_zero
    simp only [Real.log_one, sub_zero, smul_eq_mul, inv_one] at this
    exact this.congr fun x => by ring
  have h := (hl.comp hx).mul hq
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hx.eventually self_mem_nhdsWithin, self_mem_nhdsWithin] with δ h1 h2
  have h1' : ϖ * (Real.cosh (δ / 2) - 1) ≠ 0 := h1
  have h3 : Real.cosh (δ / 2) - 1 ≠ 0 := right_ne_zero_of_mul h1'
  have h2' : δ ≠ 0 := h2
  simp only [Function.comp, stepRate]
  have h5 := h0.ne'
  field_simp

/-- Turns the convergence of the rates into convergence of the powers of `stepNorm`. -/
theorem abs_exp_neg_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg h))), abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 h)]
  have h1 := Real.add_one_le_exp (-(y - x))
  have h2 : Real.exp (-y) = Real.exp (-x) * Real.exp (-(y - x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rw [h2]; nlinarith [Real.exp_pos (-x)]

/-- The density in the shape of the Fourier formula, for the comparison of the two. -/
theorem mul_logDensity_eq {ϖ δ : ℝ} (h0 : 0 < ϖ) (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) (m : ℝ) :
    δ * logDensity (n * (ϖ * δ ^ 2)) (m * δ) = Real.exp (-(m * δ / 2)) / (2 * Real.pi * √n) *
      (Real.exp (-(n * (ϖ * δ ^ 2) * (1 / 8))) *
        (√(2 * Real.pi / ϖ) * Real.exp (-(m ^ 2 / (2 * ϖ * n))))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have hs : √(2 * Real.pi * (n * (ϖ * δ ^ 2))) = √(2 * Real.pi * (n * ϖ)) * δ := by
    rw [show 2 * Real.pi * (n * (ϖ * δ ^ 2)) = 2 * Real.pi * (n * ϖ) * δ ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
  have hp : √(2 * Real.pi / ϖ) * √(2 * Real.pi * (n * ϖ)) = 2 * Real.pi * √n := by
    rw [← Real.sqrt_mul (by positivity),
      show 2 * Real.pi / ϖ * (2 * Real.pi * (n * ϖ)) = (2 * Real.pi) ^ 2 * n by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hp0 : 0 < √(2 * Real.pi * (n * ϖ)) := by positivity
  have hq : δ * (√(2 * Real.pi * (n * (ϖ * δ ^ 2))))⁻¹ =
      √(2 * Real.pi / ϖ) / (2 * Real.pi * √n) := by
    rw [hs, ← hp]
    have : 0 < √(2 * Real.pi / ϖ) := by positivity
    field_simp
  have he : Real.exp (-(m * δ + n * (ϖ * δ ^ 2) / 2) ^ 2 / (2 * (n * (ϖ * δ ^ 2)))) =
      Real.exp (-(m * δ / 2)) * (Real.exp (-(n * (ϖ * δ ^ 2) * (1 / 8))) *
        Real.exp (-(m ^ 2 / (2 * ϖ * n)))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  rw [logDensity, ← mul_assoc, hq, he]; ring

/-- **Local limit theorem.** For variance times in `[a, b]`, `a > 0`, and lattice points in the
interval `[-R, R]`, the mass of the walk at a point is the mesh times the normal density, up to
`ζ * δ`, for all small `δ`. -/
theorem latticeLaw_local_limit {ϖ : ℝ} (h0 : 0 < ϖ) (h1 : ϖ < 1) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (R : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ n : ℕ, a ≤ n * (ϖ * δ ^ 2) → n * (ϖ * δ ^ 2) ≤ b →
      ∀ i : ℤ, |i * δ| ≤ R →
        |latticeLaw ϖ δ n i - δ * logDensity (n * (ϖ * δ ^ 2)) (i * δ)| ≤ ζ * δ := by
  have hpi := Real.pi_pos
  set S : ℝ := Real.exp (R / 2) * (√ϖ / √a) / (2 * Real.pi) with hS
  have hS0 : 0 < S := by have := Real.sqrt_pos.2 h0; have := Real.sqrt_pos.2 ha; positivity
  set G₀ : ℝ := √(2 * Real.pi / ϖ) with hG₀
  have hG0 : 0 ≤ G₀ := Real.sqrt_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_integral_abs_scaledChar_sub h0 h1).eventually
    (ge_mem_nhds (show 0 < ζ / (2 * S) by positivity)))
  have hr : ∀ᶠ δ in 𝓝[>] (0 : ℝ), b * |stepRate ϖ δ - 1 / 8| * G₀ ≤ ζ / (2 * S) := by
    have := (((tendsto_stepRate h0).mono_left (nhdsWithin_mono (0 : ℝ) fun x (hx : 0 < x) =>
      hx.ne')).sub_const (1 / 8)).abs
    have := (this.const_mul b).mul_const G₀
    rw [sub_self, abs_zero, mul_zero, zero_mul] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hm : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (N + 1 : ℝ) * (ϖ * δ ^ 2) < a := by
    have : Continuous fun δ : ℝ => (N + 1 : ℝ) * (ϖ * δ ^ 2) := by fun_prop
    exact ((this.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using ha))
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hr.and hm)
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' n hna hnb i hi => ?_⟩
  obtain ⟨h2, h3⟩ := hsub ⟨hδ, hδ'⟩
  have hw : 0 < ϖ * δ ^ 2 := by positivity
  have hnN : N + 1 < n := by exact_mod_cast lt_of_mul_lt_mul_right (h3.trans_le hna) hw.le
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE := hN n (by omega)
  have hJ := (abs_sqrt_mul_integral_sub_le h0 h1 hn i).trans hE
  set J := ∫ θ in -Real.pi..Real.pi, lazyChar ϖ θ ^ n * Real.cos (i * θ) with hJd
  set v := (n : ℝ) * (ϖ * δ ^ 2) with hv
  have hv0 : 0 < v := by positivity
  set G := √(2 * Real.pi / ϖ) * Real.exp (-((i : ℝ) ^ 2 / (2 * ϖ * n))) with hG
  have hGle : G ≤ G₀ := mul_le_of_le_one_right hG0 (Real.exp_le_one_iff.2 (by
    rw [neg_nonpos]; positivity))
  have hGn : 0 ≤ G := by positivity
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hrate : 0 ≤ stepRate ϖ δ := div_nonneg (Real.log_nonneg (by
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 (Real.one_le_cosh (δ / 2)))])) hw.le
  have hdiff : latticeLaw ϖ δ n i - δ * logDensity v (i * δ) =
      Real.exp (-(i * δ / 2)) / (2 * Real.pi * √n) *
        (Real.exp (-(v * stepRate ϖ δ)) * (√n * J - G) +
          (Real.exp (-(v * stepRate ϖ δ)) - Real.exp (-(v * (1 / 8)))) * G) := by
    rw [hv, mul_logDensity_eq h0 hδ hn, latticeLaw_eq_integral, stepNorm_pow_eq h0 hδ, ← hG, ← hJd]
    field_simp
    ring
  have hpre : Real.exp (-(i * δ / 2)) / (2 * Real.pi * √n) ≤ S * δ := by
    have e1 : Real.exp (-(i * δ / 2)) ≤ Real.exp (R / 2) :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le ((i : ℝ) * δ)])
    have e2 : √a ≤ √n * √ϖ * δ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le, Real.sq_sqrt h0.le]; linarith
    have e3 : 1 / √n ≤ √ϖ / √a * δ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hsn (Real.sqrt_pos.2 ha)]; linarith
    calc Real.exp (-(i * δ / 2)) / (2 * Real.pi * √n)
        = Real.exp (-(i * δ / 2)) * (1 / √n) / (2 * Real.pi) := by field_simp
      _ ≤ Real.exp (R / 2) * (√ϖ / √a * δ) / (2 * Real.pi) := by gcongr
      _ = S * δ := by rw [hS]; ring
  have hin : |Real.exp (-(v * stepRate ϖ δ)) * (√n * J - G) +
      (Real.exp (-(v * stepRate ϖ δ)) - Real.exp (-(v * (1 / 8)))) * G| ≤ ζ / S := by
    have e1 : |Real.exp (-(v * stepRate ϖ δ)) * (√n * J - G)| ≤ ζ / (2 * S) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)).trans hJ
      rw [neg_nonpos]; positivity
    have e2 : |(Real.exp (-(v * stepRate ϖ δ)) - Real.exp (-(v * (1 / 8)))) * G| ≤ ζ / (2 * S) := by
      rw [abs_mul, abs_of_nonneg hGn]
      refine le_trans ?_ h2
      refine mul_le_mul ((abs_exp_neg_sub_le (by positivity) (by positivity)).trans ?_) hGle hGn
        (mul_nonneg (by linarith) (abs_nonneg _))
      rw [← mul_sub, abs_mul, abs_of_pos hv0]
      exact mul_le_mul_of_nonneg_right hnb (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans (le_of_eq ?_))
    field_simp; norm_num
  rw [hdiff, abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul hpre hin (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-! ## The characteristic function -/

/-- The second-order term of the characteristic function of one step. -/
theorem tendsto_cosh_sub_one_div (z : ℂ) :
    Tendsto (fun δ : ℝ => (Complex.cosh (z * δ) - 1) / (δ : ℂ) ^ 2) (𝓝[≠] 0) (𝓝 (z ^ 2 / 2)) := by
  have h1 : HasDerivAt (fun δ : ℝ => Complex.sinh (z / 2 * δ)) (z / 2) 0 := by
    have h : HasDerivAt (fun x : ℂ => Complex.sinh (z / 2 * x)) (z / 2) ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).const_mul (z / 2)).csinh
    exact h.comp_ofReal
  have h2 := h1.tendsto_slope_zero
  have h3 := (h2.pow 2).const_mul 2
  refine (h3.congr fun δ => ?_).trans (by rw [show 2 * (z / 2) ^ 2 = z ^ 2 / 2 by ring])
  have h4 : Complex.cosh (z * δ) = 2 * Complex.sinh (z / 2 * δ) ^ 2 + 1 := by
    have := Complex.cosh_two_mul (z / 2 * δ)
    rw [show 2 * (z / 2 * δ) = z * δ by ring] at this
    rw [this, Complex.cosh_sq]; ring
  rw [h4]; simp [mul_pow]; ring

/-- The power limit for exponents `n j` that need not tend to infinity, as at variance time `0`. -/
theorem tendsto_one_add_pow_of_mul {g : ℕ → ℂ} {n : ℕ → ℕ} {t : ℂ} (hg : Tendsto g atTop (𝓝 0))
    (hn : Tendsto (fun j => (n j : ℂ) * g j) atTop (𝓝 t)) :
    Tendsto (fun j => (1 + g j) ^ n j) atTop (𝓝 (Complex.exp t)) := by
  have hz : Tendsto (fun j => (n j : ℂ) * (Complex.log (1 + g j) - g j)) atTop (𝓝 0) := by
    have hb : Tendsto (fun j => ‖(n j : ℂ) * g j‖ * ‖g j‖) atTop (𝓝 0) := by
      simpa using hn.norm.mul hg.norm
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hg.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 by simp))] with j hj
    have h1 := Complex.norm_log_one_add_sub_self_le (z := g j) (by linarith)
    have h2 : (1 - ‖g j‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    rw [norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
    nlinarith [sq_nonneg ‖g j‖]
  have h := (hn.add hz).cexp
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hg.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 by simp))] with j hj
  have hne : 1 + g j ≠ 0 := fun h0 => by
    have : g j = -1 := by linear_combination h0
    rw [this] at hj; norm_num at hj
  rw [← mul_add, add_sub_cancel, Complex.exp_nat_mul, Complex.exp_log hne]

/-- **Central limit theorem for the walk.** The characteristic function of the scaled position
tends to that of the normal law with mean `-v / 2` and variance `v`. -/
theorem latticeLaw_charFun {ϖ : ℝ} (h0 : 0 < ϖ) (_h1 : ϖ < 1) {v : ℝ} (_hv : 0 ≤ v) (δ : ℕ → ℝ)
    (n : ℕ → ℕ) (hδ : ∀ j, 0 < δ j) (hδ0 : Tendsto δ atTop (𝓝 0))
    (hn : Tendsto (fun j => n j * (ϖ * δ j ^ 2)) atTop (𝓝 v)) (θ : ℝ) :
    Tendsto (fun j => ∑ i ∈ Finset.Icc (-(n j : ℤ)) (n j),
        (latticeLaw ϖ (δ j) (n j) i : ℂ) * Complex.exp (θ * (i * δ j) * Complex.I)) atTop
      (𝓝 (Complex.exp (-(v / 2) * θ * Complex.I - v * θ ^ 2 / 2))) := by
  set α : ℂ := 1 / 2 - θ * Complex.I with hα
  have hδ' : Tendsto δ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hδ0, Eventually.of_forall fun j => (hδ j).ne'⟩
  set G : ℕ → ℂ := fun j => (stepNorm ϖ (δ j) : ℂ) *
    ((Complex.cosh (α * δ j) - 1) / (δ j : ℂ) ^ 2 -
      (Complex.cosh (1 / 2 * δ j) - 1) / (δ j : ℂ) ^ 2) with hG
  have hs : Tendsto (fun j => (stepNorm ϖ (δ j) : ℂ)) atTop (𝓝 1) := by
    have hc : Continuous fun x : ℝ => (stepNorm ϖ x : ℂ) :=
      Complex.continuous_ofReal.comp ((by fun_prop : Continuous fun x : ℝ =>
        1 - ϖ + ϖ * Real.cosh (x / 2)).inv₀ fun x => (stepNorm_den_pos h0.le).ne')
    have := (hc.tendsto 0).comp hδ0
    simpa [stepNorm, Function.comp_def] using this
  have hGlim : Tendsto G atTop (𝓝 (-(1 / 2) * θ * Complex.I - θ ^ 2 / 2)) := by
    have := hs.mul (((tendsto_cosh_sub_one_div α).comp hδ').sub
      ((tendsto_cosh_sub_one_div (1 / 2)).comp hδ'))
    refine this.trans (le_of_eq ?_)
    congr 1; rw [hα]; linear_combination (θ : ℂ) ^ 2 / 2 * Complex.I_sq
  have hvδ : Tendsto (fun j => ((ϖ * δ j ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun j => ϖ * δ j ^ 2) atTop (𝓝 0) := by
      simpa using (hδ0.pow 2).const_mul ϖ
    exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp this
  have hg := hvδ.mul hGlim
  rw [zero_mul] at hg
  have hng : Tendsto (fun j => (n j : ℂ) * (((ϖ * δ j ^ 2 : ℝ) : ℂ) * G j)) atTop
      (𝓝 (-(v / 2) * θ * Complex.I - v * θ ^ 2 / 2)) := by
    have h2 := ((Complex.continuous_ofReal.tendsto v).comp hn).mul hGlim
    rw [show -((v : ℂ) / 2) * θ * Complex.I - v * θ ^ 2 / 2 =
      v * (-(1 / 2) * θ * Complex.I - θ ^ 2 / 2) by ring]
    refine h2.congr fun j => ?_
    simp only [Function.comp]; push_cast; ring
  refine (tendsto_one_add_pow_of_mul hg hng).congr fun j => ?_
  have hd : (δ j : ℂ) ≠ 0 := by exact_mod_cast (hδ j).ne'
  have hsum := sum_latticeLaw_mul_zpow ϖ (δ j) (n j) (Complex.exp_ne_zero (θ * δ j * Complex.I))
  have : ∀ i : ℤ, Complex.exp (θ * (i * δ j) * Complex.I) =
      Complex.exp (θ * δ j * Complex.I) ^ i := fun i => by
    rw [← Complex.exp_int_mul]; congr 1; ring
  simp_rw [this]
  rw [hsum]
  congr 1
  have hone : (upProb ϖ (δ j) : ℂ) + stayProb ϖ (δ j) + downProb ϖ (δ j) = 1 := by
    exact_mod_cast upProb_add_stayProb_add_downProb (δ := δ j) h0.le
  have e1 : Complex.exp (α * δ j) =
      Complex.exp (δ j / 2) * (Complex.exp (θ * δ j * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; rw [hα]; ring
  have e2 : Complex.exp (-(α * δ j)) =
      Complex.exp (-(δ j / 2)) * Complex.exp (θ * δ j * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [hα]; ring
  have e3 : (1 / 2 * δ j : ℂ) = δ j / 2 := by ring
  have hstay : (stayProb ϖ (δ j) : ℂ) = 1 - upProb ϖ (δ j) - downProb ϖ (δ j) := by
    linear_combination hone
  rw [hstay, hG]
  simp only [Complex.cosh, e1, e2, e3, upProb, downProb]
  push_cast
  field_simp
  ring

end AmericanCallFullSurfaceMinimaxFactor
