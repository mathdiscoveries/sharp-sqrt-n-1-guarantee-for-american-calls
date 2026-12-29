/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Approx
public import AmericanCallFullSurfaceMinimaxFactor.ContinuousModel
public import AmericanCallFullSurfaceMinimaxFactor.Curve
public import AmericanCallFullSurfaceMinimaxFactor.DyadicTimes
public import AmericanCallFullSurfaceMinimaxFactor.EqualPrice
public import AmericanCallFullSurfaceMinimaxFactor.Elementary
public import AmericanCallFullSurfaceMinimaxFactor.JumpModel
public import AmericanCallFullSurfaceMinimaxFactor.PathLimit

/-!
# Models in which waiting is worth almost nothing

The two constructions are put together here. Let `σ > 0`, `n ≥ 1` and `0 < t_1 < ... < t_{n+1} = T`,
let `k` be an admissible strike vector with all European prices equal to `c`, and take the curve of
strikes with European price `c` on `[t_1, T]`. For every `ε > 0`, `exercise_at_any_time` gives a
model with continuous paths in which every stopping time with values in `[t_1, T]` is worth at most
`c + ε` against this curve. `attainment_with_jumps` gives a model in which every such stopping time
is worth exactly `c`.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- An integer time after the horizon. The path laws are controlled up to this time, so that dyadic times
just after a stopping time are still in range. -/
theorem exists_integer_time (T : ℝ≥0) : ∃ b : ℝ≥0, (∃ m : ℕ, b = m) ∧ T < b := by
  obtain ⟨m, hm⟩ := exists_nat_gt T
  exact ⟨m, ⟨m, rfl⟩, hm⟩

section
variable {σ c : ℝ} {K y Θ : ℝ → ℝ}

/-- First passage to the limit: for a fixed laziness of the walk the limit law keeps an error `ε` in the
exercise bound and has the increment bound that gives continuous paths. -/
theorem exists_near_floor_law (hσ : 0 < σ) (h : IsStrikeCurve c K y Θ) {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (Q : ProbabilityMeasure (Dyadic₀ → ℝ)),
      (∀ d : Dyadic₀, (Q : Measure (Dyadic₀ → ℝ)).map (fun x => x d) = bsLaw σ d.1) ∧
      IsMartingaleLaw (Q : Measure (Dyadic₀ → ℝ)) ∧
      IsExerciseBound (fun s => K (σ ^ 2 * s)) a b (c + ε) (Q : Measure (Dyadic₀ → ℝ)) ∧
      ∀ d e : Dyadic₀, d.1 ≤ b → e.1 ≤ b →
        ∫ x, (x d - x e) ^ 4 ∂(Q : Measure (Dyadic₀ → ℝ)) ≤ C * |(d.1 : ℝ) - e.1| ^ 2 := by
  obtain ⟨C, η, Q, -, hη, hlaw, hmom, hmart, hstar, hinc⟩ := exists_approx hσ h ha hab hε
  obtain ⟨Q', h1, h2, h3, h4⟩ := exists_limit_law Q hlaw hmom hmart (fun _ => c + ε) (c + ε)
    tendsto_const_nhds hstar
  refine ⟨C, Q', h1, h2, h3, fun d e hd he => ?_⟩
  refine h4 d e (fun j => C * (|(d.1 : ℝ) - e.1| + η j) ^ 2) _ ?_ (hinc d e hd he)
  simpa using ((hη.const_add |(d.1 : ℝ) - e.1|).pow 2).const_mul C

/-- Second passage to the limit: the error in the exercise bound goes to `0`. The increment bound is
lost, and with it the continuity of the paths. -/
theorem exists_floor_law (hσ : 0 < σ) (h : IsStrikeCurve c K y Θ) {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) :
    ∃ Q : ProbabilityMeasure (Dyadic₀ → ℝ),
      (∀ d : Dyadic₀, (Q : Measure (Dyadic₀ → ℝ)).map (fun x => x d) = bsLaw σ d.1) ∧
      IsMartingaleLaw (Q : Measure (Dyadic₀ → ℝ)) ∧
      IsExerciseBound (fun s => K (σ ^ 2 * s)) a b c (Q : Measure (Dyadic₀ → ℝ)) := by
  choose C Q hQ1 hQ2 hQ3 hQ4 using fun j : ℕ =>
    exists_near_floor_law hσ h ha hab (Nat.one_div_pos_of_nat (α := ℝ) (n := j))
  have hm : ∀ d : Dyadic₀, Measurable fun x : Dyadic₀ → ℝ => x d := fun d =>
    measurable_pi_apply (X := fun _ : Dyadic₀ => ℝ) d
  obtain ⟨Q', h1, h2, h3, -⟩ := exists_limit_law (σ := σ) Q
    (fun d f => by
      have : ∀ j, ∫ x, f (x d) ∂(Q j : Measure (Dyadic₀ → ℝ)) = ∫ y, f y ∂bsLaw σ d.1 := fun j => by
        rw [← hQ1 j d, integral_map (hm d).aemeasurable (by fun_prop)]
      simp only [this, tendsto_const_nhds])
    (fun d => ⟨∫ y, y ^ 4 ∂bsLaw σ d.1, fun j => by
      have hi := integrable_pow_four_bsLaw σ d.1
      rw [← hQ1 j d] at hi ⊢
      rw [integral_map (hm d).aemeasurable (by fun_prop)]
      exact ⟨(integrable_map_measure (by fun_prop) (hm d).aemeasurable).1 hi, le_rfl⟩⟩)
    hQ2 (fun j => c + 1 / ((j : ℝ) + 1)) c
    (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c) hQ3
  exact ⟨Q', h1, h2, h3⟩

end

/-- **Exercise at any time.** Let `k` be admissible with all European prices equal to `c`, and let `κ s`
be the strike at which the European call with maturity `s` costs `c`, for `s` in `[t_1, T]`. For every
`ε > 0` there is a model with continuous paths in which `E[(M_τ - κ(τ))^+] ≤ c + ε` for every stopping
time `τ` with values in `[t_1, T]`. -/
theorem exercise_at_any_time.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c)
    (κ : Set.Iic T → ℝ) (hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M ∈ classC.{u} σ T, ∀ τ : M.Ω → Set.Iic T,
      IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
      (∀ ω, t 0 ≤ τ ω) →
      Integrable (fun ω => max (M.price (τ ω) ω - κ (τ ω)) 0) M.P ∧
        ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P ≤ c + ε := by
  obtain ⟨hc0, hc1⟩ := price_mem_Ioo hσ ht0 hk.1 (hc 0)
  obtain ⟨K, y, Θ, hK⟩ := exists_strikeCurve hc0 hc1
  obtain ⟨b, hb, hTb⟩ := exists_integer_time T
  have haT : (t 0 : ℝ≥0) ≤ T := (t 0).2
  obtain ⟨C, Q, h1, h2, h3, h4⟩ := exists_near_floor_law hσ hK ht0 (haT.trans_lt hTb) hε
  obtain ⟨M, hM, h⟩ := exists_continuous_model.{u} hb hTb ht0 haT (hK.continuousOn_time hσ) Q h1 h2
    h3 h4
  refine ⟨M, hM, fun τ hτ hτ0 => ?_⟩
  have hκK : ∀ ω, κ (τ ω) = K (σ ^ 2 * (τ ω : ℝ≥0)) := fun ω =>
    hK.eq_of_price hσ (ht0.trans_le (hτ0 ω)) (hκ _ (hτ0 ω))
  simp only [hκK]
  exact h τ hτ hτ0

/-- **Attainment with jumps.** Let `k`, `c` and `κ` be as in `exercise_at_any_time`. There is a
full-surface model in which `E[(M_τ - κ(τ))^+] = c` for every stopping time `τ` with values in
`[t_1, T]`. Its American value for the strikes `k` is exactly `c`. -/
theorem attainment_with_jumps.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c)
    (κ : Set.Iic T → ℝ) (hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) :
    ∃ M ∈ classJ.{u} σ T,
      (∀ τ : M.Ω → Set.Iic T,
        IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
        (∀ ω, t 0 ≤ τ ω) → ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c) ∧
      M.value t k = c := by
  obtain ⟨hc0, hc1⟩ := price_mem_Ioo hσ ht0 hk.1 (hc 0)
  obtain ⟨K, y, Θ, hK⟩ := exists_strikeCurve hc0 hc1
  obtain ⟨b, hb, hTb⟩ := exists_integer_time T
  have haT : (t 0 : ℝ≥0) ≤ T := (t 0).2
  obtain ⟨Q, h1, h2, h3⟩ := exists_floor_law hσ hK ht0 (haT.trans_lt hTb)
  obtain ⟨M, h⟩ := exists_jump_model.{u} hb hTb ht0 haT (hK.continuousOn_time hσ)
    Q h1 h2
    (fun s hs => hK.price σ s hσ hs) h3
  have hall : ∀ τ : M.Ω → Set.Iic T,
      IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
      (∀ ω, t 0 ≤ τ ω) → ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c := by
    intro τ hτ hτ0
    have hκK : ∀ ω, κ (τ ω) = K (σ ^ 2 * (τ ω : ℝ≥0)) := fun ω =>
      hK.eq_of_price hσ (ht0.trans_le (hτ0 ω)) (hκ _ (hτ0 ω))
    simp only [hκK]
    exact h τ hτ hτ0
  refine ⟨M, Set.mem_univ _, hall, ?_⟩
  have hκk := (equal_price_curve σ hσ n T t ht ht0 k hk c hc).2 κ hκ
  have hset : {a | ∃ ν : M.Ω → Fin (n + 1), IsExerciseRule M.filtration t ν ∧
      a = exerciseValue M.P M.price t k ν} = {c} := by
    ext a
    have hv : ∀ ν : M.Ω → Fin (n + 1), IsExerciseRule M.filtration t ν →
        exerciseValue M.P M.price t k ν = c := fun ν hν => by
      have := hall (fun ω => t (ν ω)) hν fun ω => ht.monotone (Fin.zero_le _)
      simpa only [exerciseValue, hκk] using this
    constructor
    · rintro ⟨ν, hν, rfl⟩; exact hv ν hν
    · rintro rfl
      exact ⟨fun _ => 0, isExerciseRule_const _ t 0, (hv _ (isExerciseRule_const _ t 0)).symm⟩
  rw [FullSurfaceModel.value, americanValue, hset, csSup_singleton]

end AmericanCallFullSurfaceMinimaxFactor
