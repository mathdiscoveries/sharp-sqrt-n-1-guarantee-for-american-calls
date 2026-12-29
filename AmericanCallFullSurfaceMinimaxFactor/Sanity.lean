/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Examples
public import AmericanCallFullSurfaceMinimaxFactor.Main
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Witnesses and tests

For each compared theorem, a choice of data that meets its hypotheses. For each definition of
`Challenge.lean`, a statement that holds and one that fails.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor.Sanity

open AmericanCallFullSurfaceMinimaxFactor MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## A witness for the hypotheses of each compared theorem -/

theorem full_surface_minimax_nonvacuous.{u} :
    ∃ (σ : ℝ) (_ : 0 < σ) (n : ℕ) (_ : 1 ≤ n) (T : NNReal) (t : Fin (n + 1) → ↑(Set.Iic T))
      (_ : StrictMono t) (_ : 0 < (t 0 : ℝ≥0)) (_ : (t (Fin.last n) : ℝ≥0) = T)
      (X : Set (FullSurfaceModel.{u} σ T)) (_ : X = classJ σ T ∨ X = classC σ T), True := by
  obtain ⟨T, t, k, κ, ht, h0, hT, hk, hc, hκ⟩ := exists_equal_price_setup
  exact ⟨1, one_pos, 1, le_rfl, T, t, ht, h0 ▸ one_pos, hT, classC 1 T, Or.inr rfl, trivial⟩

theorem exercise_at_any_time_nonvacuous :
    ∃ (σ : ℝ) (_ : 0 < σ) (n : ℕ) (_ : 1 ≤ n) (T : NNReal) (t : Fin (n + 1) → ↑(Set.Iic T))
      (_ : StrictMono t) (_ : 0 < (t 0 : ℝ≥0)) (_ : (t (Fin.last n) : ℝ≥0) = T)
      (k : Fin (n + 1) → ℝ) (_ : IsAdmissible k) (c : ℝ)
      (_ : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) (κ : ↑(Set.Iic T) → ℝ)
      (_ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) (ε : ℝ) (_ : 0 < ε), True := by
  obtain ⟨T, t, k, κ, ht, h0, hT, hk, hc, hκ⟩ := exists_equal_price_setup
  exact ⟨1, one_pos, 1, le_rfl, T, t, ht, h0 ▸ one_pos, hT, k, hk, 1 / 2, hc, κ,
    fun s _ => hκ s, 1, one_pos, trivial⟩

theorem attainment_with_jumps_nonvacuous :
    ∃ (σ : ℝ) (_ : 0 < σ) (n : ℕ) (_ : 1 ≤ n) (T : NNReal) (t : Fin (n + 1) → ↑(Set.Iic T))
      (_ : StrictMono t) (_ : 0 < (t 0 : ℝ≥0)) (_ : (t (Fin.last n) : ℝ≥0) = T)
      (k : Fin (n + 1) → ℝ) (_ : IsAdmissible k) (c : ℝ)
      (_ : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) (κ : ↑(Set.Iic T) → ℝ)
      (_ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c), True := by
  obtain ⟨T, t, k, κ, ht, h0, hT, hk, hc, hκ⟩ := exists_equal_price_setup
  exact ⟨1, one_pos, 1, le_rfl, T, t, ht, h0 ▸ one_pos, hT, k, hk, 1 / 2, hc, κ,
    fun s _ => hκ s, trivial⟩

theorem no_attainment_with_continuous_paths_nonvacuous :
    ∃ (σ : ℝ) (_ : 0 < σ) (n : ℕ) (_ : 1 ≤ n) (T : NNReal) (t : Fin (n + 1) → ↑(Set.Iic T))
      (_ : StrictMono t) (_ : 0 < (t 0 : ℝ≥0)) (_ : (t (Fin.last n) : ℝ≥0) = T)
      (k : Fin (n + 1) → ℝ) (_ : IsAdmissible k) (c : ℝ)
      (_ : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) (κ : ↑(Set.Iic T) → ℝ)
      (_ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c), True :=
  attainment_with_jumps_nonvacuous

theorem equal_price_curve_nonvacuous :
    ∃ (σ : ℝ) (_ : 0 < σ) (n : ℕ) (T : NNReal) (t : Fin (n + 1) → ↑(Set.Iic T))
      (_ : StrictMono t) (_ : 0 < (t 0 : ℝ≥0)) (k : Fin (n + 1) → ℝ) (_ : IsAdmissible k) (c : ℝ)
      (_ : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c), True := by
  obtain ⟨T, t, k, κ, ht, h0, hT, hk, hc, hκ⟩ := exists_equal_price_setup
  exact ⟨1, one_pos, 1, T, t, ht, h0 ▸ one_pos, k, hk, 1 / 2, hc, trivial⟩

theorem elementary_bounds_nonvacuous.{u} :
    ∃ (σ : ℝ) (_ : 0 < σ) (n : ℕ) (T : NNReal) (t : Fin (n + 1) → ↑(Set.Iic T))
      (_ : StrictMono t) (_ : 0 < (t 0 : ℝ≥0)) (_ : Fin (n + 1) → ℝ)
      (_ : FullSurfaceModel.{u} σ T), True := by
  obtain ⟨T, t, k, κ, ht, h0, hT, hk, hc, hκ⟩ := exists_equal_price_setup
  exact ⟨1, one_pos, 1, T, t, ht, h0 ▸ one_pos, k, (classC_nonempty 1 T).some, trivial⟩

theorem dividend_reduction_nonvacuous : ∃ _ : ℕ, True := ⟨1, trivial⟩

/-- The Brownian motions in part 5 of `full_surface_minimax` exist in every universe. For `σ = 1` and two
dates, the rule built from one of them is at least the first European price. -/
theorem brownian_hypothesis_satisfiable.{v} (T : ℝ≥0) (t : Fin 2 → Set.Iic T) (k : Fin 2 → ℝ) :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
      (hW : ∀ s, StronglyMeasurable (W s)), IsBrownianReal W P ∧
        bsCall 1 (t 0 : ℝ≥0) (k 0) ≤ blackScholesRule 1 t P W hW k := by
  obtain ⟨Ω, m, P, W, hW, -, hB⟩ := exists_brownian.{v}
  exact ⟨Ω, m, P, W, hW, hB, bsCall_le_americanValue
    (fun i => hasLaw_blackScholesPrice hB.toIsPreBrownianReal 1 T (t i)) k 0⟩

/-! ## The surface -/

theorem bsLaw_time_zero (σ : ℝ) : bsLaw σ 0 = Measure.dirac 1 := by
  have h : Measurable fun x : ℝ => Real.exp (σ * x - σ ^ 2 * ((0 : ℝ≥0) : ℝ) / 2) := by fun_prop
  rw [bsLaw, gaussianReal_zero_var]
  refine (Measure.map_dirac' h 0).trans ?_
  simp

theorem bsLaw_one_ne_dirac : bsLaw 1 1 ≠ Measure.dirac 1 := by
  intro h
  have h1 := (sqrt_bsLaw 1 1).2
  rw [h, integral_dirac, Real.sqrt_one, eq_comm, Real.exp_eq_one_iff] at h1
  norm_num at h1

theorem bsCall_time_zero (σ x : ℝ) : bsCall σ 0 x = max (1 - x) 0 := by
  rw [bsCall, bsLaw_time_zero, integral_dirac]

theorem bsCall_ne_intrinsic : bsCall 1 1 1 ≠ 0 :=
  (bsCall_pos one_pos one_pos 1).ne'

theorem fullSurfaceModel_exists.{u} (σ : ℝ) (T : ℝ≥0) : Nonempty (FullSurfaceModel.{u} σ T) :=
  ⟨(classC_nonempty σ T).some⟩

theorem constant_price_not_fullSurfaceModel :
    ¬ ∃ M : FullSurfaceModel.{0} 1 1, ∀ s ω, M.price s ω = 1 := by
  rintro ⟨M, hM⟩
  have h := (M.law ⟨1, le_rfl⟩).map_eq
  have h2 : M.price ⟨1, le_rfl⟩ = fun _ => (1 : ℝ) := funext fun ω => hM _ ω
  rw [h2, Measure.map_const, measure_univ, one_smul] at h
  exact bsLaw_one_ne_dirac h.symm

theorem mem_classJ (σ : ℝ) (T : ℝ≥0) (M : FullSurfaceModel.{0} σ T) : M ∈ classJ σ T :=
  Set.mem_univ M

theorem classJ_ne_empty (σ : ℝ) (T : ℝ≥0) : classJ.{0} σ T ≠ ∅ :=
  ((classC_nonempty σ T).mono (Set.subset_univ _)).ne_empty

theorem classC_has_member (σ : ℝ) (T : ℝ≥0) : (classC.{0} σ T).Nonempty :=
  classC_nonempty σ T

theorem classC_ne_classJ : classC.{0} 1 1 ≠ classJ.{0} 1 1 := by
  obtain ⟨M, hM⟩ := exists_model_not_continuous
  exact fun h => hM (h ▸ Set.mem_univ M)

/-! ## Dividends and strikes -/

theorem remainingDividends_example :
    remainingDividends ![(3 : ℝ), 5] 0 = 8 ∧ remainingDividends ![(3 : ℝ), 5] 1 = 5 ∧
      remainingDividends ![(3 : ℝ), 5] 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [remainingDividends, Fin.sum_univ_two, Fin.le_def]
  norm_num

theorem remainingDividends_excludes_paid : remainingDividends ![(3 : ℝ), 5] 1 ≠ 8 := by
  rw [remainingDividends_example.2.1]; norm_num

theorem effectiveStrike_example :
    effectiveStrike 10 ![(3 : ℝ), 5] 0 = 2 ∧ effectiveStrike 10 ![(3 : ℝ), 5] 1 = 5 ∧
      effectiveStrike 10 ![(3 : ℝ), 5] 2 = 10 := by
  obtain ⟨h0, h1, h2⟩ := remainingDividends_example
  refine ⟨?_, ?_, ?_⟩ <;> simp only [effectiveStrike, h0, h1, h2] <;> norm_num

theorem effectiveStrike_ne_strike : effectiveStrike 10 ![(3 : ℝ), 5] 0 ≠ 10 := by
  rw [effectiveStrike_example.1]; norm_num

theorem isAdmissible_example : IsAdmissible ![(2 : ℝ), 5, 10] := by
  refine ⟨by norm_num, Fin.strictMono_iff_lt_succ.2 fun i => ?_⟩
  fin_cases i <;> norm_num [Matrix.cons_val_succ]

theorem not_isAdmissible_equal : ¬ IsAdmissible ![(2 : ℝ), 2] := fun h =>
  lt_irrefl (2 : ℝ) (h.2 (show (0 : Fin 2) < 1 by decide))

theorem not_isAdmissible_zero : ¬ IsAdmissible ![(0 : ℝ), 1] := fun h => lt_irrefl (0 : ℝ) h.1

/-! ## Exercise rules and values -/

theorem isExerciseRule_fixed_date (i : Fin 2) : IsExerciseRule blindFiltration toyDates fun _ => i :=
  isExerciseRule_const _ _ i

/-- Choosing the date by the point of the sample space needs information that the filtration lacks. -/
theorem not_isExerciseRule_insider :
    ¬ IsExerciseRule blindFiltration toyDates fun b => if b = true then 0 else 1 := by
  intro h
  have h1 : MeasurableSet[⊥] {b : Bool | ((toyDates (if b = true then 0 else 1) :
    Set.Iic (1 : ℝ≥0)) : WithTop (Set.Iic (1 : ℝ≥0))) ≤ ((⟨0, zero_le_one⟩ : Set.Iic (1 : ℝ≥0)) :
      WithTop (Set.Iic (1 : ℝ≥0)))} := h ⟨0, zero_le_one⟩
  rw [MeasurableSpace.measurableSet_bot_iff] at h1
  rcases h1 with h1 | h1
  · have : true ∈ (∅ : Set Bool) := h1 ▸ (by simp [toyDates])
    exact this
  · have : false ∈ {b : Bool | ((toyDates (if b = true then 0 else 1) :
      Set.Iic (1 : ℝ≥0)) : WithTop (Set.Iic (1 : ℝ≥0))) ≤ ((⟨0, zero_le_one⟩ :
        Set.Iic (1 : ℝ≥0)) : WithTop (Set.Iic (1 : ℝ≥0)))} := h1 ▸ Set.mem_univ _
    have h2 : (toyDates 1 : Set.Iic (1 : ℝ≥0)) ≤ ⟨0, zero_le_one⟩ := WithTop.coe_le_coe.1 this
    have h3 : (1 : ℝ≥0) ≤ 0 := h2
    exact absurd h3 (not_le.2 one_pos)

/-- With the constant price `3` and strikes `1, 2`, exercise at the date with index `i` pays `2, 1`. -/
theorem exerciseValue_example (i : Fin 2) :
    exerciseValue (@Measure.dirac Bool ⊤ true) (fun _ _ => 3) toyDates ![1, 2] (fun _ => i) =
      ![2, 1] i := by
  rw [exerciseValue, integral_const]
  fin_cases i <;> simp <;> norm_num

theorem exerciseValue_ne_zero :
    exerciseValue (@Measure.dirac Bool ⊤ true) (fun _ _ => 3) toyDates ![1, 2] (fun _ => 0) ≠ 0 := by
  rw [exerciseValue_example]; norm_num

/-- With the constant price `3` and strikes `1, 2` it is best to exercise at the first date. -/
theorem americanValue_example :
    americanValue blindFiltration (@Measure.dirac Bool ⊤ true) (fun _ _ => 3) toyDates ![1, 2] =
      2 := by
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 0, isExerciseRule_const _ _ 0,
    (exerciseValue_example 0).symm⟩, ?_⟩
  rintro _ ⟨ν, -, rfl⟩
  rw [exerciseValue]
  refine (integral_mono_of_nonneg (g := fun _ => (2 : ℝ)) (ae_of_all _ fun b => le_max_right _ _)
    (integrable_const _) (ae_of_all _ fun b => ?_)).trans (by simp)
  have : ∀ i : Fin 2, max ((3 : ℝ) - ![1, 2] i) 0 ≤ 2 := fun i => by
    fin_cases i <;> norm_num
  exact this (ν b)

theorem americanValue_ne_last_payoff :
    americanValue blindFiltration (@Measure.dirac Bool ⊤ true) (fun _ _ => 3) toyDates ![1, 2] ≠
      1 := by
  rw [americanValue_example]; norm_num

theorem value_ge_european (T : ℝ≥0) (t : Fin 2 → Set.Iic T) (k : Fin 2 → ℝ)
    (M : FullSurfaceModel.{0} 1 T) (i : Fin 2) : bsCall 1 (t i : ℝ≥0) (k i) ≤ M.value t k :=
  bsCall_le_americanValue (fun i => M.law (t i)) k i

theorem value_ne_zero (k : Fin 2 → ℝ) (M : FullSurfaceModel.{0} 1 1) :
    FullSurfaceModel.value M toyDates k ≠ 0 :=
  (lt_of_lt_of_le (bsCall_pos one_pos one_pos (k 1)) (value_ge_european 1 toyDates k M 1)).ne'

/-! ## The Black-Scholes price and the rules -/

theorem brownianFiltration_knows_present (s : Set.Iic (1 : ℝ≥0)) :
    MeasurableSpace.comap (toyProcess (s : ℝ≥0)) inferInstance ≤
      brownianFiltration (m := ⊤) toyProcess toyProcess_stronglyMeasurable 1 s :=
  le_iSup₂_of_le (f := fun (j : Set.Iic (1 : ℝ≥0)) (_ : j ≤ s) =>
    MeasurableSpace.comap (toyProcess (j : ℝ≥0)) inferInstance) s le_rfl le_rfl

theorem brownianFiltration_ignores_future :
    ¬ MeasurableSpace.comap (toyProcess 1) inferInstance ≤
      brownianFiltration (m := ⊤) toyProcess toyProcess_stronglyMeasurable 1 ⟨0, zero_le_one⟩ := by
  intro h
  have hbot : brownianFiltration (m := ⊤) toyProcess toyProcess_stronglyMeasurable 1
      ⟨0, zero_le_one⟩ ≤ ⊥ := by
    refine iSup₂_le fun j hj => ?_
    have hj0 : (j : ℝ≥0) = 0 := le_antisymm hj zero_le
    have : toyProcess (j : ℝ≥0) = fun _ => 0 := by funext b; simp [toyProcess, hj0]
    simp only [this, MeasurableSpace.comap_const, le_refl]
  have h1 : MeasurableSet[MeasurableSpace.comap (toyProcess 1) inferInstance]
      (toyProcess 1 ⁻¹' {1}) := ⟨{1}, measurableSet_singleton _, rfl⟩
  have h2 := (h.trans hbot) _ h1
  rw [MeasurableSpace.measurableSet_bot_iff] at h2
  rcases h2 with h2 | h2
  · have : true ∈ (∅ : Set Bool) := h2 ▸ (by simp [toyProcess])
    exact this
  · have : false ∈ toyProcess 1 ⁻¹' {1} := h2 ▸ Set.mem_univ _
    simp [toyProcess] at this

theorem blackScholesPrice_time_zero (σ : ℝ) :
    blackScholesPrice σ (fun _ (_ : Unit) => 0) 1 ⟨0, zero_le_one⟩ () = 1 := by
  simp [blackScholesPrice]

theorem blackScholesPrice_has_drift_term :
    blackScholesPrice 1 (fun _ (_ : Unit) => 0) 1 ⟨1, le_rfl⟩ () ≠ 1 := by
  simp only [blackScholesPrice, ne_eq, Real.exp_eq_one_iff]
  norm_num

theorem isEuropeanRule_const : IsEuropeanRule (n := 1) fun _ => 1 := fun _ _ => one_pos

theorem not_isEuropeanRule_zero : ¬ IsEuropeanRule (n := 2) fun _ => 0 := fun h =>
  lt_irrefl (0 : ℝ) (h _ isAdmissible_example)

theorem rootSumSquareRule_zero_strikes : rootSumSquareRule 1 toyDates (fun _ => 0) = √2 := by
  have : ∀ s : ℝ≥0, bsCall 1 s 0 = 1 := fun s => by simpa using bsCall_of_nonpos 1 s le_rfl
  simp only [rootSumSquareRule, this]
  norm_num

theorem rootSumSquareRule_ne_one : rootSumSquareRule 1 toyDates (fun _ => 0) ≠ 1 := by
  rw [rootSumSquareRule_zero_strikes, Ne, Real.sqrt_eq_one]; norm_num

theorem blackScholesRule_ne_zero (k : Fin 2 → ℝ) {Ω : Type} {m : MeasurableSpace Ω} (P : Measure Ω)
    (W : ℝ≥0 → Ω → ℝ) (hW : ∀ s, StronglyMeasurable (W s)) (hB : IsBrownianReal W P) :
    blackScholesRule 1 toyDates P W hW k ≠ 0 :=
  (lt_of_lt_of_le (bsCall_pos one_pos one_pos (k 1)) (bsCall_le_americanValue
    (fun i => hasLaw_blackScholesPrice hB.toIsPreBrownianReal 1 1 (toyDates i)) k 1)).ne'

theorem worstFactor_empty (R : (Fin 2 → ℝ) → ℝ) :
    worstFactor (∅ : Set (FullSurfaceModel.{0} 1 1)) toyDates R = 0 := by
  simp [worstFactor]

/-- A European-only rule has a factor of at least `1`, here for three dates and `σ = T = 1`. -/
theorem one_le_worstFactor (R : (Fin 3 → ℝ) → ℝ) (hR : IsEuropeanRule R)
    (t : Fin 3 → Set.Iic (1 : ℝ≥0)) (ht : 0 < (t 0 : ℝ≥0)) :
    1 ≤ worstFactor (classC.{0} 1 1) t R := by
  obtain ⟨M, hM⟩ := classC_nonempty.{0} 1 1
  have hA : 0 < M.value t ![(2 : ℝ), 5, 10] := lt_of_lt_of_le (bsCall_pos one_pos ht _)
    (bsCall_le_americanValue (fun i => M.law (t i)) _ 0)
  have hr := hR _ isAdmissible_example
  refine le_trans ?_ (le_iSup₂_of_le ![(2 : ℝ), 5, 10] isAdmissible_example
    (le_iSup₂_of_le M hM le_rfl))
  rw [ENNReal.one_le_ofReal]
  rcases le_total (M.value t ![(2 : ℝ), 5, 10]) (R ![(2 : ℝ), 5, 10]) with h | h
  · exact le_max_of_le_left ((one_le_div hA).2 h)
  · exact le_max_of_le_right ((one_le_div hr).2 h)

theorem worstFactor_ne_zero (t : Fin 3 → Set.Iic (1 : ℝ≥0)) (ht : 0 < (t 0 : ℝ≥0)) :
    worstFactor (classC.{0} 1 1) t (fun _ => 1) ≠ 0 :=
  (lt_of_lt_of_le one_pos (one_le_worstFactor _ (fun _ _ => one_pos) t ht)).ne'

theorem valueSpread_empty :
    valueSpread (∅ : Set (FullSurfaceModel.{0} 1 1)) toyDates = 0 := by
  simp [valueSpread]

theorem valueSpread_ne_zero (t : Fin 3 → Set.Iic (1 : ℝ≥0)) (ht : 0 < (t 0 : ℝ≥0)) :
    valueSpread (classC.{0} 1 1) t ≠ 0 := by
  obtain ⟨M, hM⟩ := classC_nonempty.{0} 1 1
  have hA : 0 < M.value t ![(2 : ℝ), 5, 10] := lt_of_lt_of_le (bsCall_pos one_pos ht _)
    (bsCall_le_americanValue (fun i => M.law (t i)) _ 0)
  have h1 : 1 ≤ valueSpread (classC.{0} 1 1) t := by
    refine le_trans ?_ (le_iSup₂_of_le ![(2 : ℝ), 5, 10] isAdmissible_example
      (le_iSup₂_of_le M hM (le_iSup₂_of_le M hM le_rfl)))
    rw [div_self hA.ne', ENNReal.ofReal_one]
  exact (lt_of_lt_of_le one_pos h1).ne'

end AmericanCallFullSurfaceMinimaxFactor.Sanity
