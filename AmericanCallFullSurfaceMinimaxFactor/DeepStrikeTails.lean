/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BlackScholes
public import AmericanCallFullSurfaceMinimaxFactor.Elementary

/-!
# The price at deep strikes

Fix `σ > 0` and a maturity `s > 0`, and write the strike as `exp (x * (σ * √s))`. For `x ≥ 0` the
price lies between `exp (-(x + A) ^ 2 / 2)`, with a constant `A ≥ 0` that does not depend on `x`,
and `exp (-x ^ 2 / 2 + σ * √s * x / 2)`. So if the price is `exp (-G ^ 2 / 2)` with `G ≥ 0`, then
`x` is within a bounded distance of `G` (`strike_log_near`).
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The price as an integral against the normal law, the form in which the tail bounds are read off. -/
theorem bsCall_eq_gaussian (σ : ℝ) (s : ℝ≥0) (k : ℝ) :
    bsCall σ s k = ∫ w, max (Real.exp (σ * w - σ ^ 2 * s / 2) - k) 0 ∂gaussianReal 0 s := by
  rw [bsCall, bsLaw, integral_map (measurable_bsMap σ s).aemeasurable (by fun_prop)]

/-- Chernoff's bound: the upper half of the comparison of the price with a normal tail. Here `S` is the
standard deviation of the logarithm of the price and `x` is the logarithm of the strike divided by `S`. -/
theorem bsCall_le_exp {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    bsCall σ s (Real.exp (x * (σ * √s))) ≤ Real.exp (-x ^ 2 / 2 + σ * √s * x / 2) := by
  set S := σ * √(s : ℝ) with hS
  have hs' : (0 : ℝ) < s := hs
  have hS0 : 0 < S := mul_pos hσ (Real.sqrt_pos.2 hs')
  have hSS : S ^ 2 = σ ^ 2 * s := by rw [hS, mul_pow, Real.sq_sqrt hs'.le]
  set α := x / S with hα
  have hα0 : 0 ≤ α := div_nonneg hx hS0.le
  have hαS : α * S = x := div_mul_cancel₀ _ hS0.ne'
  obtain ⟨h1, h2⟩ := integral_exp_gaussian' ((1 + α) * σ)
    (-(1 + α) * (σ ^ 2 * s / 2) - α * (x * S)) s
  have h3 : bsCall σ s (Real.exp (x * S)) ≤ ∫ w, Real.exp ((1 + α) * σ * w +
      (-(1 + α) * (σ ^ 2 * s / 2) - α * (x * S))) ∂gaussianReal 0 s := by
    rw [bsCall_eq_gaussian]
    refine integral_mono ?_ h1 fun w => ?_
    · exact ((integrable_exp_gaussian σ s).sub (integrable_const _)).pos_part
    · refine max_le ?_ (Real.exp_pos _).le
      rcases le_total (σ * w - σ ^ 2 * s / 2) (x * S) with h | h
      · have := Real.exp_le_exp.2 h
        have := Real.exp_pos ((1 + α) * σ * w + (-(1 + α) * (σ ^ 2 * s / 2) - α * (x * S)))
        simp only; linarith
      · have := Real.exp_pos (x * S)
        have h5 : Real.exp (σ * w - σ ^ 2 * s / 2) ≤
            Real.exp ((1 + α) * σ * w + (-(1 + α) * (σ ^ 2 * s / 2) - α * (x * S))) :=
          Real.exp_le_exp.2 (by nlinarith)
        simp only; linarith
  refine h3.trans (h2.le.trans (Real.exp_le_exp.2 (le_of_eq ?_)))
  have e1 : (s : ℝ) * ((1 + α) * σ) ^ 2 / 2 = (S + x) ^ 2 / 2 := by
    rw [← hαS]; linear_combination (-(1 + α) ^ 2 / 2) * hSS
  have e2 : (1 + α) * (σ ^ 2 * s / 2) = S * (S + x) / 2 := by
    rw [← hαS]; linear_combination (-(1 + α) / 2) * hSS
  have e3 : α * (x * S) = x ^ 2 := by rw [← hαS]; ring
  rw [e1, neg_mul, e2, e3]; ring

/-- The lower half of the comparison of the price with a normal tail. It uses the normal mass of one
interval whose length is one standard deviation. -/
theorem exp_le_bsCall {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x →
      Real.exp (-(x + A) ^ 2 / 2) ≤ bsCall σ s (Real.exp (x * (σ * √s))) := by
  set S := σ * √(s : ℝ) with hS
  have hs' : (0 : ℝ) < s := hs
  have hq : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs'
  have hS0 : 0 < S := mul_pos hσ hq
  have hSS : S ^ 2 = σ ^ 2 * s := by rw [hS, mul_pow, Real.sq_sqrt hs'.le]
  set B := (Real.log 2 + S ^ 2 / 2) / S with hB
  have hB0 : 0 ≤ B := div_nonneg (add_nonneg (Real.log_nonneg one_le_two) (by positivity)) hS0.le
  have hBS : B * S = Real.log 2 + S ^ 2 / 2 := div_mul_cancel₀ _ hS0.ne'
  refine ⟨B + 1 + 2, by positivity, fun x hx => ?_⟩
  set k := Real.exp (x * S) with hk
  have hk1 : 1 ≤ k := Real.one_le_exp (by positivity)
  set I := Set.Icc ((x + B) * √(s : ℝ)) ((x + B + 1) * √(s : ℝ)) with hI
  have hIm : MeasurableSet I := measurableSet_Icc
  have h1 : (gaussianReal 0 s).real I ≤ bsCall σ s k := by
    rw [bsCall_eq_gaussian, ← integral_indicator_one hIm]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hIm)
      (((integrable_exp_gaussian σ s).sub (integrable_const _)).pos_part) fun w => ?_
    by_cases hw : w ∈ I
    · simp only [Set.indicator_of_mem hw, Pi.one_apply]
      refine le_max_of_le_left ?_
      have h2 : Real.log 2 + x * S ≤ σ * w - σ ^ 2 * s / 2 := by
        have := mul_le_mul_of_nonneg_left hw.1 hσ.le
        have e : σ * ((x + B) * √(s : ℝ)) = x * S + B * S := by rw [hS]; ring
        rw [e, hBS] at this; linarith
      have h3 := Real.exp_le_exp.2 h2
      rw [Real.exp_add, Real.exp_log two_pos] at h3
      linarith
    · simp only [Set.indicator_of_notMem hw]; exact le_max_right _ _
  refine le_trans ?_ h1
  have h4 : (gaussianReal 0 s).real I = ∫ w in I, gaussianPDFReal 0 s w := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hs.ne' _, ENNReal.toReal_ofReal]
    exact integral_nonneg fun w => gaussianPDFReal_nonneg _ _ _
  have hvol : volume.real I = √(s : ℝ) := by
    rw [hI, Real.volume_real_Icc_of_le (by nlinarith)]; ring
  have h5 : (√(2 * Real.pi * s))⁻¹ * Real.exp (-(x + B + 1) ^ 2 / 2) * √(s : ℝ) ≤
      ∫ w in I, gaussianPDFReal 0 s w := by
    rw [← hvol, mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrableOn_const (by rw [hI]; simp))
      (integrable_gaussianPDFReal 0 s).integrableOn hIm fun w hw => ?_
    rw [gaussianPDFReal]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h6 : 0 ≤ w := le_trans (by positivity) hw.1
    have h7 : w ^ 2 ≤ (x + B + 1) ^ 2 * s := by
      have := pow_le_pow_left₀ h6 hw.2 2
      rwa [mul_pow, Real.sq_sqrt hs'.le] at this
    rw [sub_zero, div_le_div_iff₀ two_pos (by positivity)]; nlinarith
  rw [h4]
  refine le_trans ?_ h5
  have h8 : (√(2 * Real.pi * s))⁻¹ * Real.exp (-(x + B + 1) ^ 2 / 2) * √(s : ℝ) =
      (√(2 * Real.pi))⁻¹ * Real.exp (-(x + B + 1) ^ 2 / 2) := by
    rw [Real.sqrt_mul (by positivity)]; field_simp
  rw [h8]
  have h9 : Real.exp (-2) ≤ (√(2 * Real.pi))⁻¹ := by
    rw [Real.exp_neg]
    refine inv_anti₀ (by positivity) ?_
    have h10 : √(2 * Real.pi) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_le_four]⟩
    have := Real.add_one_le_exp (2 : ℝ); linarith
  calc Real.exp (-(x + (B + 1 + 2)) ^ 2 / 2) ≤ Real.exp (-2 + -(x + B + 1) ^ 2 / 2) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = Real.exp (-2) * Real.exp (-(x + B + 1) ^ 2 / 2) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right h9 (Real.exp_pos _).le

/-- For the price `exp (-G ^ 2 / 2)` with `G ≥ 0`, a normalised log strike `x ≥ 0` differs from `G`
by a bounded amount. Used with the same `G` for all exercise dates. -/
theorem strike_log_near {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x G : ℝ, 0 ≤ x → 0 ≤ G →
      bsCall σ s (Real.exp (x * (σ * √s))) = Real.exp (-G ^ 2 / 2) → |x - G| ≤ A := by
  obtain ⟨A, hA, h⟩ := exp_le_bsCall hσ hs
  set S := σ * √(s : ℝ) with hS
  have hS0 : 0 ≤ S := by positivity
  refine ⟨max A S, le_max_of_le_left hA, fun x G hx hG he => ?_⟩
  have h1 := h x hx
  have h2 := bsCall_le_exp hσ hs hx
  rw [he, Real.exp_le_exp] at h1 h2
  rw [abs_le]
  constructor
  · have : G ≤ x + A := abs_le_of_sq_le_sq' (by linarith) (by positivity) |>.2
    linarith [le_max_left A S]
  · by_contra hcon
    have h3 : S < x - G := (le_max_right A S).trans_lt (not_le.1 hcon)
    nlinarith

end AmericanCallFullSurfaceMinimaxFactor
