/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction
public import AmericanCallFullSurfaceMinimaxFactor.MillsRatio
public import AmericanCallFullSurfaceMinimaxFactor.StrictPrice
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The equal-price strike curve

For a price `0 < c < 1`, `exists_strikeCurve` gives the curve `K` of the strikes of price `c`, as
a function of the variance time `v`, together with the lower end `y` and the coefficient `Θ`, twice
the ideal downward jump rate in variance time before slack.
With `w = √v`, `d = -log (K v) / w - w / 2`, `h = mills d` and `g = d + h`, they are
`y v = K v * g / (w + g)` and `Θ v = h * (w + g) / w ^ 2`. The curve is differentiated with the
implicit function theorem, and the budget is `mills_budget`.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

/-! ## The price in closed form -/

theorem tendsto_bellInt_atBot : Tendsto bellInt atBot (𝓝 0) := by
  simpa using tendsto_pow_mul_atBot bellInt_pos bellInt_le_exp 0

/-- Upper tails of a normal density with standard deviation `w`. Used for the price and for the
integral in the budget. -/
theorem normal_tail (m a : ℝ) {w : ℝ} (hw : 0 < w) :
    IntegrableOn (fun r => (√(2 * Real.pi * w ^ 2))⁻¹ * Real.exp (-(r - m) ^ 2 / (2 * w ^ 2)))
      (Ioi a) ∧
    ∫ r in Ioi a, (√(2 * Real.pi * w ^ 2))⁻¹ * Real.exp (-(r - m) ^ 2 / (2 * w ^ 2)) =
      bellInt ((m - a) / w) / √(2 * Real.pi) := by
  have hpi : 0 < √(2 * Real.pi) := by positivity
  have hd : ∀ r ∈ Ici a, HasDerivAt (fun r => -(bellInt ((m - r) / w) / √(2 * Real.pi)))
      ((√(2 * Real.pi * w ^ 2))⁻¹ * Real.exp (-(r - m) ^ 2 / (2 * w ^ 2))) r := fun r _ => by
    have h1 : HasDerivAt (fun r => (m - r) / w) (-1 / w) r :=
      ((hasDerivAt_id r).const_sub m).div_const w
    refine (((hasDerivAt_bellInt _).comp r h1).div_const (√(2 * Real.pi))).neg.congr_deriv ?_
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) (w ^ 2), Real.sqrt_sq hw.le, bell]
    have : -((m - r) / w) ^ 2 / 2 = -(r - m) ^ 2 / (2 * w ^ 2) := by field_simp; ring
    rw [this]; field_simp
  have ht : Tendsto (fun r => -(bellInt ((m - r) / w) / √(2 * Real.pi))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r => (m - r) / w) atTop atBot :=
      (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot).atBot_div_const hw
    simpa using ((tendsto_bellInt_atBot.comp h1).div_const (√(2 * Real.pi))).neg
  have hn : ∀ r ∈ Ioi a, 0 ≤ (√(2 * Real.pi * w ^ 2))⁻¹ * Real.exp (-(r - m) ^ 2 / (2 * w ^ 2)) :=
    fun r _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]; ring

/-- For `p = (w, u)` with `w > 0`, the price of a call with log strike `u` at variance time `w ^ 2`,
times `√(2 π)`. -/
def priceFn (p : ℝ × ℝ) : ℝ :=
  bellInt (-p.2 / p.1 + p.1 / 2) - Real.exp p.2 * bellInt (-p.2 / p.1 - p.1 / 2)

theorem bsCall_eq_priceFn {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) {x : ℝ} (hx : 0 < x) :
    bsCall σ s x = priceFn (√(σ ^ 2 * s), Real.log x) / √(2 * Real.pi) := by
  have hs' : (0 : ℝ) < s := hs
  set q := √(s : ℝ) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hs'
  have hsq : (s : ℝ) = q ^ 2 := (Real.sq_sqrt hs'.le).symm
  have hw : √(σ ^ 2 * s) = σ * q := by rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  set a := (Real.log x + σ ^ 2 * s / 2) / σ with ha
  obtain ⟨i1, e1⟩ := normal_tail (σ * s) a hq0
  obtain ⟨i0, e0⟩ := normal_tail 0 a hq0
  have h1 : bsCall σ s x = ∫ z in Ioi a,
      ((√(2 * Real.pi * q ^ 2))⁻¹ * Real.exp (-(z - σ * s) ^ 2 / (2 * q ^ 2)) -
        x * ((√(2 * Real.pi * q ^ 2))⁻¹ * Real.exp (-(z - 0) ^ 2 / (2 * q ^ 2)))) := by
    rw [bsCall, bsLaw, integral_map (measurable_bsMap σ s).aemeasurable (by fun_prop),
      integral_gaussianReal_eq_integral_smul hs.ne', ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [gaussianPDFReal, smul_eq_mul]
    have hE : Real.exp (-(z - σ * s) ^ 2 / (2 * q ^ 2)) =
        Real.exp (σ * z - σ ^ 2 * s / 2) * Real.exp (-(z - 0) ^ 2 / (2 * q ^ 2)) := by
      rw [← Real.exp_add, hsq]; congr 1; field_simp; ring
    have hiff : a < z ↔ x < Real.exp (σ * z - σ ^ 2 * s / 2) := by
      rw [ha, div_lt_iff₀ hσ, ← Real.log_lt_iff_lt_exp hx]
      constructor <;> intro h <;> linarith
    rw [← hsq]
    by_cases hz : a < z
    · rw [← hsq] at hE
      rw [indicator_of_mem (mem_Ioi.2 hz), max_eq_left (by linarith [hiff.1 hz]), hE]
      ring
    · rw [indicator_of_notMem (by simpa using hz), max_eq_right, mul_zero]
      linarith [not_lt.1 (mt hiff.2 hz)]
  rw [h1, integral_sub i1 (i0.const_mul x), integral_const_mul x, e1, e0, priceFn, hw,
    Real.exp_log hx]
  have a1 : (σ * s - a) / q = -Real.log x / (σ * q) + σ * q / 2 := by
    rw [ha, hsq]; field_simp; ring
  have a0 : (0 - a) / q = -Real.log x / (σ * q) - σ * q / 2 := by
    rw [ha, hsq]; field_simp; ring
  simp only [a1, a0]; ring

theorem priceFn_strictAnti {w : ℝ} (hw : 0 < w) : StrictAnti fun u => priceFn (w, u) := by
  intro u v huv
  have hv : 0 < (w ^ 2).toNNReal := Real.toNNReal_pos.2 (pow_pos hw 2)
  have h := bsCall_strictAnti one_pos hv (Real.exp_lt_exp.2 huv)
  rw [bsCall_eq_priceFn one_pos hv (Real.exp_pos _), bsCall_eq_priceFn one_pos hv (Real.exp_pos _),
    div_lt_div_iff_of_pos_right (by positivity)] at h
  simpa [Real.coe_toNNReal _ (sq_nonneg w), Real.sqrt_sq hw.le] using h

/-! ## The derivative of the curve -/

theorem contDiff_bellInt : ContDiff ℝ 1 bellInt := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_bellInt x).differentiableAt, ?_⟩
  have : deriv bellInt = bell := funext fun x => (hasDerivAt_bellInt x).deriv
  rw [this]; exact continuous_bell

theorem hasStrictFDerivAt_priceFn {w : ℝ} (hw : 0 < w) (u : ℝ) :
    HasStrictFDerivAt priceFn (fderiv ℝ priceFn (w, u)) (w, u) := by
  have : ContDiffAt ℝ 1 priceFn (w, u) := by
    have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => -p.2 / p.1) (w, u) :=
      contDiffAt_snd.neg.div contDiffAt_fst hw.ne'
    have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.1 / 2) (w, u) := contDiffAt_fst.div_const 2
    exact (contDiff_bellInt.contDiffAt.comp _ (h1.add h2)).sub
      ((Real.contDiff_exp.contDiffAt.comp _ contDiffAt_snd).mul
        (contDiff_bellInt.contDiffAt.comp _ (h1.sub h2)))
  exact this.hasStrictFDerivAt one_ne_zero

/-- The derivative of the price along a curve. The terms with the density cancel, except one. -/
theorem hasDerivAt_priceFn_comp {f e : ℝ → ℝ} {f' e' r : ℝ} (hf : HasDerivAt f f' r)
    (he : HasDerivAt e e' r) (hw : 0 < f r) :
    HasDerivAt (fun r => priceFn (f r, e r))
      (Real.exp (e r) * (bell (-e r / f r - f r / 2) * f' - bellInt (-e r / f r - f r / 2) * e'))
      r := by
  have h1 := he.neg.div hf hw.ne'
  have h2 := hf.div_const 2
  have hb : bell (-e r / f r + f r / 2) = Real.exp (e r) * bell (-e r / f r - f r / 2) := by
    rw [bell, bell, ← Real.exp_add]; congr 1; field_simp; ring
  refine (((hasDerivAt_bellInt _).comp r (h1.add h2)).sub
    (he.exp.mul ((hasDerivAt_bellInt _).comp r (h1.sub h2)))).congr_deriv ?_
  simp only [Function.comp, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.neg_apply]
  rw [hb]; field_simp; ring

theorem hasDerivAt_logStrike {U : ℝ → ℝ} {C : ℝ} (hU : ∀ w, 0 < w → priceFn (w, U w) = C) {w : ℝ}
    (hw : 0 < w) : HasDerivAt U (mills (-U w / w - w / 2)) w := by
  have hs := hasStrictFDerivAt_priceFn hw (U w)
  set L := fderiv ℝ priceFn (w, U w) with hL
  have hN := bellInt_pos (-U w / w - w / 2)
  have hu : L (0, 1) = -(Real.exp (U w) * bellInt (-U w / w - w / 2)) := by
    have h1 : HasDerivAt (fun r : ℝ => (w, r)) ((0 : ℝ), (1 : ℝ)) (U w) :=
      (hasDerivAt_const _ w).prodMk (hasDerivAt_id _)
    have h2 := hs.hasFDerivAt.comp_hasDerivAt (U w) h1
    have h3 := hasDerivAt_priceFn_comp (hasDerivAt_const (U w) w) (hasDerivAt_id (U w)) hw
    refine (h2.unique h3).trans ?_
    simp only [id]; ring
  have hne : L (0, 1) ≠ 0 := by
    rw [hu]; exact neg_ne_zero.2 (mul_pos (Real.exp_pos _) hN).ne'
  have hinv : (L ∘L .inr ℝ ℝ ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hne), ?_⟩
    ext; simp
  have hψ := hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  set ψ := hs.implicitFunctionOfProdDomain hinv
  have hUψ : U =ᶠ[𝓝 w] ψ := by
    filter_upwards [hs.eventually_apply_implicitFunctionOfProdDomain hinv, eventually_gt_nhds hw]
      with r h1 h2
    refine (priceFn_strictAnti h2).injective ?_
    rw [hU r h2, h1, hU w hw]
  have hd : DifferentiableAt ℝ U w := (hψ.hasFDerivAt.differentiableAt).congr_of_eventuallyEq hUψ
  have h1 := hasDerivAt_priceFn_comp (hasDerivAt_id w) hd.hasDerivAt hw
  have h2 : HasDerivAt (fun r => priceFn (id r, U r)) 0 w := by
    refine (hasDerivAt_const w C).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hw] with r hr
    exact hU r hr
  have h3 := h1.unique h2
  simp only [id, mul_one] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'
  have h5 : deriv U w = mills (-U w / w - w / 2) := by
    rw [mills, eq_div_iff hN.ne']; linarith
  rw [← h5]; exact hd.hasDerivAt

/-! ## The curve -/

theorem exists_strikeCurve {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ K y Θ : ℝ → ℝ, IsStrikeCurve c K y Θ := by
  have hex : ∀ v : ℝ, ∃ x, 0 < x ∧ bsCall 1 v.toNNReal x = c := fun v =>
    exists_strike 1 v.toNNReal hc0 hc1
  choose K hK0 hK using hex
  have hsq2 : (0 : ℝ) < √(2 * Real.pi) := by positivity
  have hP : ∀ v, 0 < v → priceFn (√v, Real.log (K v)) = c * √(2 * Real.pi) := fun v hv => by
    have := hK v
    rw [bsCall_eq_priceFn one_pos (Real.toNNReal_pos.2 hv) (hK0 v), div_eq_iff hsq2.ne',
      Real.coe_toNNReal _ hv.le, one_pow, one_mul] at this
    exact this
  let U : ℝ → ℝ := fun w => Real.log (K (w ^ 2))
  have hU : ∀ w, 0 < w → priceFn (w, U w) = c * √(2 * Real.pi) := fun w hw => by
    have := hP (w ^ 2) (pow_pos hw 2)
    rwa [Real.sqrt_sq hw.le] at this
  have hUd := fun w hw => hasDerivAt_logStrike hU (w := w) hw
  let D : ℝ → ℝ := fun v => -U (√v) / √v - √v / 2
  have hUv : ∀ v, 0 < v → U (√v) = Real.log (K v) := fun v hv => by
    simp only [U, Real.sq_sqrt hv.le]
  have hKe : ∀ v, 0 < v → K v = Real.exp (U (√v)) := fun v hv => by
    rw [hUv v hv, Real.exp_log (hK0 v)]
  have hUc : ContinuousOn (fun v => U (√v)) (Ioi 0) := fun v hv =>
    ((hUd _ (Real.sqrt_pos.2 hv)).continuousAt.comp
      Real.continuous_sqrt.continuousAt).continuousWithinAt
  have hsc : ContinuousOn (fun v => √v) (Ioi 0) := Real.continuous_sqrt.continuousOn
  have hs0 : ∀ v ∈ Ioi (0 : ℝ), √v ≠ 0 := fun v hv => (Real.sqrt_pos.2 hv).ne'
  have hDc : ContinuousOn D (Ioi 0) := (hUc.neg.div hsc hs0).sub (hsc.div_const 2)
  have hKc : ContinuousOn K (Ioi 0) :=
    (Real.continuous_exp.comp_continuousOn hUc).congr fun v hv => hKe v hv
  have hmc : Continuous mills :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_mills x).continuousAt
  have hhc : ContinuousOn (fun v => mills (D v)) (Ioi 0) := hmc.comp_continuousOn hDc
  have hwg : ∀ v, 0 < v → 0 < √v + (D v + mills (D v)) := fun v hv =>
    add_pos (Real.sqrt_pos.2 hv) (add_mills_pos _)
  refine ⟨K, fun v => K v * (D v + mills (D v)) / (√v + (D v + mills (D v))),
    fun v => mills (D v) * (√v + (D v + mills (D v))) / √v ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun v hv => div_pos (mul_pos (hK0 v) (add_mills_pos _)) (hwg v hv)
  · intro v hv
    rw [div_lt_iff₀ (hwg v hv)]
    have := mul_pos (hK0 v) (Real.sqrt_pos.2 hv)
    linarith
  · exact fun v hv => div_pos (mul_pos (mills_pos _) (hwg v hv)) (pow_pos (Real.sqrt_pos.2 hv) 2)
  · exact (hKc.mul (hDc.add hhc)).div (hsc.add (hDc.add hhc)) fun v hv => (hwg v hv).ne'
  · exact (hhc.mul (hsc.add (hDc.add hhc))).div (hsc.pow 2) fun v hv => pow_ne_zero 2 (hs0 v hv)
  · intro v hv
    have hw := Real.sqrt_pos.2 hv
    have h1 := ((hUd _ hw).comp v (Real.hasDerivAt_sqrt hv.ne')).exp
    have h2 : K =ᶠ[𝓝 v] fun v => Real.exp ((U ∘ fun v => √v) v) := by
      filter_upwards [eventually_gt_nhds hv] with r hr using hKe r hr
    refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
    have := hwg v hv
    simp only [Function.comp]
    rw [← hKe v hv]
    change K v * (mills (D v) * _) = _
    field_simp
    ring
  · intro v hv u
    have hw := Real.sqrt_pos.2 hv
    have hv2 : √v ^ 2 = v := Real.sq_sqrt hv.le
    set w := √v with hwdef
    set r := (u - U w) / w with hr
    have hDw : D v = -U w / w - w / 2 := rfl
    have hT : ∀ b, ∫ r in Ioi b, logDensity v r = bellInt ((-(v / 2) - b) / w) / √(2 * Real.pi) :=
      fun b => by
        rw [← (normal_tail (-(v / 2)) b hw).2, hv2]
        simp only [logDensity, sub_neg_eq_add]
    have hbud := mills_budget (D v) r hw
    have e1 : (-(v / 2) - max u (Real.log (K v))) / w = D v - max r 0 := by
      have hm : max u (U w) = U w + w * max r 0 := by
        rw [mul_max_of_nonneg _ _ hw.le, mul_zero, hr, mul_div_cancel₀ _ hw.ne', ← max_add_add_left]
        simp
      rw [← hUv v hv, hm, hDw, ← hv2]; field_simp; ring
    have e2 : logDensity v u = bell (D v - r) / (√(2 * Real.pi) * w) := by
      rw [logDensity, Real.sqrt_mul (by positivity), ← hwdef, bell, hDw, hr, ← hv2, inv_mul_eq_div]
      congr 2; field_simp; ring
    have e3 : K v * Real.exp (-u) = Real.exp (-(w * r)) := by
      rw [hKe v hv, ← Real.exp_add]; congr 1; rw [hr]; field_simp; ring
    rw [hT, e1, e2]
    have hg : 0 < w + (D v + mills (D v)) := hwg v hv
    have hg' := hg.ne'
    have e4 : (1 - K v * (D v + mills (D v)) / (w + (D v + mills (D v))) * Real.exp (-u)) *
        (mills (D v) * (w + (D v + mills (D v))) / w ^ 2) = mills (D v) *
        (1 + (D v + mills (D v)) * (1 - Real.exp (-(w * r))) / w) / w := by
      rw [← e3]; field_simp; ring
    rw [e4, div_mul_div_comm, mul_comm w (√(2 * Real.pi))]
    exact div_le_div_of_nonneg_right hbud (by positivity)
  · intro σ s hσ hs
    have hv : 0 < σ ^ 2 * (s : ℝ) := mul_pos (pow_pos hσ 2) hs
    rw [bsCall_eq_priceFn hσ hs (hK0 _), hP _ hv, mul_div_cancel_right₀ _ hsq2.ne']

end AmericanCallFullSurfaceMinimaxFactor
