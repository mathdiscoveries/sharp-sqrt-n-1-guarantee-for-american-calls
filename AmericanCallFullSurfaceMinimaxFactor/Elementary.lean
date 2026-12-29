/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Surface

/-!
# Elementary bounds and the reduction to strike vectors

Section 1 of the written proof, and the passage from dividends to strikes in the setting.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section
universe u
variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {σ : ℝ} {T : ℝ≥0} {n : ℕ}
  {𝓕 : Filtration (Set.Iic T) m} {M : Set.Iic T → Ω → ℝ} {t : Fin (n + 1) → Set.Iic T}

theorem integral_payoff (hlaw : ∀ i, HasLaw (M (t i)) (bsLaw σ (t i : ℝ≥0)) P)
    (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    Integrable (fun ω => max (M (t i) ω - k i) 0) P ∧
      ∫ ω, max (M (t i) ω - k i) 0 ∂P = bsCall σ (t i : ℝ≥0) (k i) :=
  ⟨(hlaw i).integrable_comp (integrable_payoff σ _ _),
    (hlaw i).integral_comp (f := fun y => max (y - k i) 0) (by fun_prop)⟩

/-- The upper half of (1.1), for a single exercise rule. -/
theorem exerciseValue_le (hlaw : ∀ i, HasLaw (M (t i)) (bsLaw σ (t i : ℝ≥0)) P)
    (k : Fin (n + 1) → ℝ) (ν : Ω → Fin (n + 1)) :
    exerciseValue P M t k ν ≤ ∑ i, bsCall σ (t i : ℝ≥0) (k i) := by
  simp_rw [← fun i => (integral_payoff hlaw k i).2]
  rw [← integral_finsetSum _ fun i _ => (integral_payoff hlaw k i).1]
  refine integral_mono_of_nonneg (ae_of_all _ fun ω => le_max_right _ _)
    (integrable_finsetSum _ fun i _ => (integral_payoff hlaw k i).1) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun i => max (M (t i) ω - k i) 0)
    (fun i _ => le_max_right _ _) (Finset.mem_univ (ν ω))

theorem isExerciseRule_const (𝓕 : Filtration (Set.Iic T) m) (t : Fin (n + 1) → Set.Iic T)
    (i : Fin (n + 1)) : IsExerciseRule 𝓕 t (fun _ => i) :=
  isStoppingTime_const 𝓕 (t i)

theorem bddAbove_exerciseValue (hlaw : ∀ i, HasLaw (M (t i)) (bsLaw σ (t i : ℝ≥0)) P)
    (k : Fin (n + 1) → ℝ) :
    BddAbove {a | ∃ ν : Ω → Fin (n + 1), IsExerciseRule 𝓕 t ν ∧ a = exerciseValue P M t k ν} :=
  ⟨_, by rintro _ ⟨ν, -, rfl⟩; exact exerciseValue_le hlaw k ν⟩

theorem bsCall_le_americanValue (hlaw : ∀ i, HasLaw (M (t i)) (bsLaw σ (t i : ℝ≥0)) P)
    (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    bsCall σ (t i : ℝ≥0) (k i) ≤ americanValue 𝓕 P M t k :=
  le_csSup (bddAbove_exerciseValue hlaw k)
    ⟨fun _ => i, isExerciseRule_const 𝓕 t i, (integral_payoff hlaw k i).2.symm⟩

theorem americanValue_le_sum (hlaw : ∀ i, HasLaw (M (t i)) (bsLaw σ (t i : ℝ≥0)) P)
    (k : Fin (n + 1) → ℝ) :
    americanValue 𝓕 P M t k ≤ ∑ i, bsCall σ (t i : ℝ≥0) (k i) :=
  csSup_le ⟨_, fun _ => 0, isExerciseRule_const 𝓕 t 0, rfl⟩ (by
    rintro _ ⟨ν, -, rfl⟩; exact exerciseValue_le hlaw k ν)
end

/-- The bounds (1.1) of Section 1. -/
theorem elementary_bounds.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (k : Fin (n + 1) → ℝ) (M : FullSurfaceModel.{u} σ T) :
    (∀ i, ∫ ω, max (M.price (t i) ω - k i) 0 ∂M.P = bsCall σ (t i : ℝ≥0) (k i)) ∧
    (∀ i, 0 < bsCall σ (t i : ℝ≥0) (k i)) ∧
    BddAbove {a | ∃ ν : M.Ω → Fin (n + 1),
      IsExerciseRule M.filtration t ν ∧ a = exerciseValue M.P M.price t k ν} ∧
    (∀ i, bsCall σ (t i : ℝ≥0) (k i) ≤ M.value t k) ∧
    M.value t k ≤ ∑ i, bsCall σ (t i : ℝ≥0) (k i) :=
  have hlaw : ∀ i, HasLaw (M.price (t i)) (bsLaw σ (t i : ℝ≥0)) M.P := fun i => M.law (t i)
  ⟨fun i => (integral_payoff hlaw k i).2,
    fun i => bsCall_pos hσ (lt_of_lt_of_le ht0 (ht.monotone (Fin.zero_le i))) _,
    bddAbove_exerciseValue hlaw k, fun i => bsCall_le_americanValue hlaw k i,
    americanValue_le_sum hlaw k⟩

/-- The description of the admissible strike vectors in the setting. -/
theorem dividend_reduction (n : ℕ) :
    (∀ k : Fin (n + 1) → ℝ, IsAdmissible k ↔
      ∃ (K : ℝ) (d : Fin n → ℝ), (∀ j, 0 < d j) ∧ 0 < effectiveStrike K d 0 ∧
        k = effectiveStrike K d) ∧
    ∀ (K : ℝ) (d : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ),
      max (x + remainingDividends d i - K) 0 = max (x - effectiveStrike K d i) 0 := by
  have hstep : ∀ (K : ℝ) (d : Fin n → ℝ) (j : Fin n),
      effectiveStrike K d j.succ - effectiveStrike K d j.castSucc = d j := by
    intro K d j
    simp only [effectiveStrike, remainingDividends, sub_sub_sub_cancel_left,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      have : (l : ℕ) ≠ j := fun h => hl (Fin.ext h)
      have e : j.succ ≤ l.castSucc ↔ j.castSucc ≤ l.castSucc := by
        simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega
      simp [e]
    · simp
  have hlast : ∀ (K : ℝ) (d : Fin n → ℝ), effectiveStrike K d (Fin.last n) = K := by
    intro K d
    simp only [effectiveStrike, remainingDividends]
    rw [Finset.sum_eq_zero, sub_zero]
    intro j _
    simp
  refine ⟨fun k => ⟨fun hk => ?_, ?_⟩, fun K d i x => ?_⟩
  · let d : Fin n → ℝ := fun j => k j.succ - k j.castSucc
    have hkd : k = effectiveStrike (k (Fin.last n)) d := by
      funext i
      induction i using Fin.reverseInduction with
      | last => rw [hlast]
      | cast j ih =>
        have := hstep (k (Fin.last n)) d j
        rw [← ih] at this
        simp only [d] at this ⊢
        linarith
    refine ⟨k (Fin.last n), d, fun j => sub_pos.2 (hk.2 Fin.castSucc_lt_succ), ?_, hkd⟩
    rw [← hkd]; exact hk.1
  · rintro ⟨K, d, hd, h0, rfl⟩
    refine ⟨h0, Fin.strictMono_iff_lt_succ.2 fun j => ?_⟩
    linarith [hstep K d j, hd j]
  · congr 1; simp only [effectiveStrike]; ring

end AmericanCallFullSurfaceMinimaxFactor
