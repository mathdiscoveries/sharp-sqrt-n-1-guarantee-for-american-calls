/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Surface

/-!
# The European price falls strictly in the strike

For a positive volatility and a positive maturity, `x ↦ bsCall σ s x` is strictly decreasing on
the whole real line. So a European price is attained by at most one real strike.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem bsCall_strictAnti {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) :
    StrictAnti (bsCall σ s) := by
  intro a b hab
  refine lt_of_le_of_ne (bsCall_antitone σ s hab.le) fun he => ?_
  have hi := (integrable_payoff σ s a).sub (integrable_payoff σ s b)
  have hnn : ∀ y : ℝ, 0 ≤ max (y - a) 0 - max (y - b) 0 := fun y =>
    sub_nonneg.2 (max_le_max (by linarith) le_rfl)
  have h0 : ∫ y, (max (y - a) 0 - max (y - b) 0) ∂bsLaw σ s = 0 := by
    rw [integral_sub (integrable_payoff σ s a) (integrable_payoff σ s b)]
    exact sub_eq_zero.2 he.symm
  have hae := (integral_eq_zero_iff_of_nonneg hnn hi).1 h0
  have hb : bsCall σ s a = 0 := by
    rw [bsCall]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hae] with y hy
    simp only [Pi.zero_apply] at hy ⊢
    by_contra hne
    have hya : a < y := by
      by_contra hle
      exact hne (max_eq_right (by linarith))
    rw [max_eq_left (by linarith : 0 ≤ y - a)] at hy
    rcases le_total (y - b) 0 with h | h
    · rw [max_eq_right h] at hy; linarith
    · rw [max_eq_left h] at hy; linarith
  exact (bsCall_pos hσ hs a).ne' hb

end AmericanCallFullSurfaceMinimaxFactor
