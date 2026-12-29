/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.DeepStrikeTails

/-!
# Two deep strikes are rarely passed together

For a process with the finite-dimensional laws of a Brownian motion, `σ > 0` and two dates
`0 < s < r`, `overlap_le` bounds the mean payoff at `r` over the event that the price at `s` is
above its own strike. Let `A ≥ 0` and `G ≥ 0`. If both normalised log strikes are within `A` of `G`,
the bound is `exp (-G ^ 2 / (1 + √s / √r) + 2 * (σ * √r + A) * G)`. The proof is an exponential
bound in two variables.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section
universe u
variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- The joint exponential moment at two times, by independent increments. It feeds the two-variable
Chernoff bound of `overlap_le`. -/
theorem integral_exp_two_times (hB : IsPreBrownianReal W P)
    {s r : ℝ≥0} (hsr : s ≤ r) (a b : ℝ) :
    Integrable (fun ω => Real.exp (a * W s ω + b * W r ω)) P ∧
      ∫ ω, Real.exp (a * W s ω + b * W r ω) ∂P =
        Real.exp ((a ^ 2 * s + 2 * a * b * s + b ^ 2 * r) / 2) := by
  have hlaw : HasLaw (fun ω => W r ω - W s ω) (gaussianReal 0 (r - s)) P := by
    simpa [add_tsub_cancel_of_le hsr] using (hB.shift s).hasLaw_eval (r - s)
  have hind : IndepFun (fun ω => W s ω) (fun ω => W r ω - W s ω) P := by
    have h := (hB.indepFun_shift s).comp (φ := fun x : ℝ≥0 → ℝ => x (r - s))
      (ψ := fun x : Set.Iic s → ℝ => x ⟨s, le_rfl⟩)
      (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _)
      (measurable_pi_apply (X := fun _ : Set.Iic s => ℝ) _)
    have h' := h.symm
    simpa [Function.comp_def, add_tsub_cancel_of_le hsr] using h'
  obtain ⟨g1, g2⟩ := integral_exp_gaussian' (a + b) 0 s
  obtain ⟨g3, g4⟩ := integral_exp_gaussian' b 0 (r - s)
  have hX : Integrable (fun ω => Real.exp ((a + b) * W s ω + 0)) P :=
    (hB.hasLaw_eval s).integrable_comp g1
  have hY : Integrable (fun ω => Real.exp (b * (W r ω - W s ω) + 0)) P := hlaw.integrable_comp g3
  have hXY := hind.comp (φ := fun x : ℝ => Real.exp ((a + b) * x + 0))
    (ψ := fun x : ℝ => Real.exp (b * x + 0)) (by fun_prop) (by fun_prop)
  have he : (fun ω => Real.exp (a * W s ω + b * W r ω)) =
      (fun ω => Real.exp ((a + b) * W s ω + 0)) * fun ω => Real.exp (b * (W r ω - W s ω) + 0) := by
    funext ω; rw [Pi.mul_apply, ← Real.exp_add]; congr 1; ring
  have e1 : ∫ ω, Real.exp ((a + b) * W s ω + 0) ∂P = Real.exp (s * (a + b) ^ 2 / 2 + 0) := by
    rw [← g2]
    exact (hB.hasLaw_eval s).integral_comp (f := fun x => Real.exp ((a + b) * x + 0)) (by fun_prop)
  have e2 : ∫ ω, Real.exp (b * (W r ω - W s ω) + 0) ∂P =
      Real.exp ((r - s : ℝ≥0) * b ^ 2 / 2 + 0) := by
    rw [← g4]
    exact hlaw.integral_comp (f := fun x => Real.exp (b * x + 0)) (by fun_prop)
  refine ⟨he ▸ hXY.integrable_mul hX hY, ?_⟩
  have e3 := hXY.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable
  rw [he]
  refine e3.trans ?_
  simp only [Function.comp_def]
  rw [e1, e2, ← Real.exp_add, NNReal.coe_sub hsr]
  congr 1; ring

/-- The overlap of two dates with deep strikes has the exponent `G ^ 2 / (1 + q)` with
`q = √(s / r) < 1`, larger than the exponent `G ^ 2 / 2` of the common price. -/
theorem overlap_le (hB : IsPreBrownianReal W P)
    {σ : ℝ} (hσ : 0 < σ) {s r : ℝ≥0} (hs : 0 < s) (hsr : s < r) {A G x z : ℝ} (hA : 0 ≤ A)
    (hG : 0 ≤ G) (hx : |x - G| ≤ A) (hz : |z - G| ≤ A) :
    ∫ ω, (if Real.exp (x * (σ * √s)) < Real.exp (σ * W s ω - σ ^ 2 * s / 2) then
        max (Real.exp (σ * W r ω - σ ^ 2 * r / 2) - Real.exp (z * (σ * √r))) 0 else 0) ∂P ≤
      Real.exp (-G ^ 2 / (1 + √s / √r) + 2 * (σ * √r + A) * G) := by
  have hs' : (0 : ℝ) < s := hs
  have hsr' : (s : ℝ) < r := hsr
  have hr' : (0 : ℝ) < r := hs'.trans hsr'
  set p := √(s : ℝ) with hp
  set w := √(r : ℝ) with hw
  have hp0 : 0 < p := Real.sqrt_pos.2 hs'
  have hw0 : 0 < w := Real.sqrt_pos.2 hr'
  have hpp : p ^ 2 = s := Real.sq_sqrt hs'.le
  have hww : w ^ 2 = r := Real.sq_sqrt hr'.le
  have hpw : p ≤ w := Real.sqrt_le_sqrt hsr'.le
  set q := p / w with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := (div_le_one hw0).2 hpw
  have hqw : q * w = p := div_mul_cancel₀ _ hw0.ne'
  set l := G / (1 + q) with hl
  have hl0 : 0 ≤ l := by positivity
  have hlq : l * (1 + q) = G := div_mul_cancel₀ _ (by positivity)
  have hlG : l ≤ G := by nlinarith
  obtain ⟨h1, h2⟩ := integral_exp_two_times hB hsr.le (l / p) (σ + l / w)
  set C := -(l * (σ * p) / 2) - l * x - ((σ * w) ^ 2 / 2 + l * (σ * w) / 2) - l * z with hC
  have h3 : ∀ ω, (if Real.exp (x * (σ * p)) < Real.exp (σ * W s ω - σ ^ 2 * s / 2) then
      max (Real.exp (σ * W r ω - σ ^ 2 * r / 2) - Real.exp (z * (σ * w))) 0 else 0) ≤
      Real.exp (l / p * W s ω + (σ + l / w) * W r ω) * Real.exp C := by
    intro ω
    rw [← Real.exp_add]
    split_ifs with hlt
    · rw [Real.exp_lt_exp] at hlt
      refine max_le ?_ (Real.exp_pos _).le
      rcases le_total (σ * W r ω - σ ^ 2 * r / 2) (z * (σ * w)) with h | h
      · have := Real.exp_le_exp.2 h
        have := Real.exp_pos (l / p * W s ω + (σ + l / w) * W r ω + C)
        linarith
      · have h5 : Real.exp (σ * W r ω - σ ^ 2 * r / 2) ≤
            Real.exp (l / p * W s ω + (σ + l / w) * W r ω + C) := by
          refine Real.exp_le_exp.2 ?_
          have e1 : l / p * W s ω - l * (σ * p) / 2 - l * x =
              l / (σ * p) * (σ * W s ω - σ ^ 2 * s / 2 - x * (σ * p)) := by
            rw [← hpp]; field_simp
          have e2 : l / w * W r ω - l * (σ * w) / 2 - l * z =
              l / (σ * w) * (σ * W r ω - σ ^ 2 * r / 2 - z * (σ * w)) := by
            rw [← hww]; field_simp
          have e3 : 0 ≤ l / (σ * p) * (σ * W s ω - σ ^ 2 * s / 2 - x * (σ * p)) :=
            mul_nonneg (by positivity) (by linarith)
          have e4 : 0 ≤ l / (σ * w) * (σ * W r ω - σ ^ 2 * r / 2 - z * (σ * w)) :=
            mul_nonneg (by positivity) (by linarith)
          have e5 : σ ^ 2 * (r : ℝ) = (σ * w) ^ 2 := by rw [mul_pow, hww]
          rw [hC, ← e5]; linarith
        have := Real.exp_pos (z * (σ * w))
        linarith
    · exact (Real.exp_pos _).le
  refine (integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (h1.mul_const _)
    (ae_of_all _ h3)).trans ?_
  · simp only [Pi.zero_apply]; split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  rw [integral_mul_const, h2, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have e1 : (l / p) ^ 2 * s = l ^ 2 := by rw [← hpp]; field_simp
  have e2 : 2 * (l / p) * (σ + l / w) * s = 2 * l * (σ * w + l) * q := by
    rw [← hpp, hq]; field_simp
  have e3 : (σ + l / w) ^ 2 * r = (σ * w + l) ^ 2 := by rw [← hww]; field_simp
  have e4 : -G ^ 2 / (1 + q) = l ^ 2 * (1 + q) - 2 * l * G := by
    rw [← hlq]; field_simp; ring
  rw [e1, e2, e3, e4, hC]
  have h6 : l * (G - A) ≤ l * x := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hx).1]) hl0
  have h7 : l * (G - A) ≤ l * z := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 hz).1]) hl0
  have h8 : 0 ≤ l * (σ * p) := by positivity
  have h9 : l * (σ * w) * q ≤ l * (σ * w) * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
  have h10 : l * (σ * w + A) ≤ G * (σ * w + A) := mul_le_mul_of_nonneg_right hlG (by positivity)
  have h11 : 0 ≤ l * (σ * w) := by positivity
  nlinarith

end

end AmericanCallFullSurfaceMinimaxFactor
