/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Attainment
public import AmericanCallFullSurfaceMinimaxFactor.DeepStrikes
public import AmericanCallFullSurfaceMinimaxFactor.NoAttainment
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The sharp factor

The main theorem, for `σ > 0`, `n ≥ 1`, dates `0 < t_1 < ... < t_{n+1} = T` and admissible strikes
`0 < k_1 < ... < k_{n+1}`. The elementary bounds put every American value between the largest and
the sum of the European prices, and the root-sum-square rule is within the factor `√(n + 1)` of all
such values. For admissible strikes with equal prices there are models close to the lower end
(`exists_value_le`), and for suitable deep strikes with equal prices the Black-Scholes model is
close to the upper end (`exists_deep_strikes`), so no rule does better.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Two numbers between the largest and the sum of `n + 1` numbers differ by a factor of at most
`n + 1`. This is the upper bound for the spread and for the Black-Scholes rule. -/
theorem div_le_card {n : ℕ} {a : Fin (n + 1) → ℝ} {A B : ℝ} (hB : ∀ i, a i ≤ B) (hB0 : 0 < B)
    (hA : A ≤ ∑ i, a i) : A / B ≤ (n : ℝ) + 1 := by
  rw [div_le_iff₀ hB0]
  refine hA.trans ((Finset.sum_le_sum fun i _ => hB i).trans (le_of_eq ?_))
  simp

/-- The root-sum-square is within a factor `√(n + 1)` of every number between the largest and the
sum of the prices. -/
theorem rootSumSquare_factor {n : ℕ} {a : Fin (n + 1) → ℝ} {A : ℝ} (ha : ∀ i, 0 < a i)
    (hA1 : ∀ i, a i ≤ A) (hA2 : A ≤ ∑ i, a i) :
    max (√(∑ i, a i ^ 2) / A) (A / √(∑ i, a i ^ 2)) ≤ √((n : ℝ) + 1) := by
  have hA0 : 0 < A := (ha 0).trans_le (hA1 0)
  have hS : 0 < ∑ i, a i ^ 2 := Finset.sum_pos (fun i _ => pow_pos (ha i) 2) Finset.univ_nonempty
  refine max_le ?_ ?_
  · rw [div_le_iff₀ hA0, ← Real.sqrt_sq hA0.le, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i).le (hA1 i) 2).trans (le_of_eq ?_)
    simp
  · rw [div_le_iff₀ (Real.sqrt_pos.2 hS), ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    refine (pow_le_pow_left₀ hA0.le hA2 2).trans ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    simpa using this

section
variable {σ : ℝ} {T : ℝ≥0} {n : ℕ} {t : Fin (n + 1) → Set.Iic T}

/-- The floor: models with continuous paths whose American value is close to the common price. -/
theorem exists_value_le.{u} (hσ : 0 < σ) (hn : 1 ≤ n) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T) {k : Fin (n + 1) → ℝ} (hk : IsAdmissible k) {c : ℝ}
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) {ε : ℝ} (hε : 0 < ε) :
    ∃ M ∈ classC.{u} σ T, M.value t k ≤ c + ε := by
  classical
  obtain ⟨hcurve, hκk⟩ := equal_price_curve σ hσ n T t ht ht0 k hk c hc
  set κ : Set.Iic T → ℝ := fun s => if hs : t 0 ≤ s then (hcurve s hs).choose else 0 with hκdef
  have hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c := fun s hs => by
    simp only [hκdef, dite_eq_left hs]
    exact (hcurve s hs).choose_spec.1
  obtain ⟨M, hM, h⟩ := exercise_at_any_time.{u} σ hσ n hn T t ht ht0 htT k hk c hc κ hκ ε hε
  refine ⟨M, hM, csSup_le ⟨_, fun _ => 0, isExerciseRule_const _ t 0, rfl⟩ ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  have := (h (fun ω => t (ν ω)) hν fun ω => ht.monotone (Fin.zero_le _)).2
  simpa only [exerciseValue, hκk κ hκ] using this

/-- The Black-Scholes rule obeys the elementary bounds, on any probability space with a Brownian
motion. -/
theorem blackScholesRule_bounds.{v} {Ω : Type v} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : ∀ s, StronglyMeasurable (W s)) (hB : IsPreBrownianReal W P)
    (k : Fin (n + 1) → ℝ) :
    (∀ i, bsCall σ (t i : ℝ≥0) (k i) ≤ blackScholesRule σ t P W hW k) ∧
      blackScholesRule σ t P W hW k ≤ ∑ i, bsCall σ (t i : ℝ≥0) (k i) :=
  ⟨bsCall_le_americanValue (fun i => hasLaw_blackScholesPrice hB σ T (t i)) k,
    americanValue_le_sum (fun i => hasLaw_blackScholesPrice hB σ T (t i)) k⟩

/-- For one strike vector, two models with continuous paths whose American values have a ratio near
`n + 1`. The lower bounds for the spread and for an arbitrary European-only rule come from this. The
one for the Black-Scholes rule is proved from the same two constructions, with the given Brownian
motion. -/
theorem exists_floor_and_ceiling.{u} (hσ : 0 < σ) (hn : 1 ≤ n) (ht : StrictMono t)
    (ht0 : 0 < (t 0 : ℝ≥0)) (htT : (t (Fin.last n) : ℝ≥0) = T) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : Fin (n + 1) → ℝ, IsAdmissible k ∧ ∃ M ∈ classC.{u} σ T, ∃ M' ∈ classC.{u} σ T,
      ((n : ℝ) + 1 - ε) / (1 + ε) ≤ M'.value t k / M.value t k := by
  obtain ⟨k, c, hk, hc0, hc, hBS⟩ := exists_deep_strikes.{u} hσ ht ht0 hε
  obtain ⟨M, hM, hMv⟩ := exists_value_le.{u} hσ hn ht ht0 htT hk hc (mul_pos hε hc0)
  obtain ⟨Ω, m, P, W, hW, hcont, hB⟩ := exists_brownian.{u}
  refine ⟨k, hk, M, hM, gbmModel σ T P W hW hB.toIsPreBrownianReal
    fun ω s => (hcont ω).continuousWithinAt, fun ω => ?_, ?_⟩
  · change Continuous fun s : Set.Iic T =>
      Real.exp (σ * W (s : ℝ≥0) ω - σ ^ 2 * ((s : ℝ≥0) : ℝ) / 2)
    have := hcont ω
    fun_prop
  · have h1 : ((n : ℝ) + 1 - ε) * c ≤ blackScholesRule σ t P W hW k :=
      hBS Ω m P W hW hB.toIsPreBrownianReal
    have hpos : 0 < M.value t k :=
      ((elementary_bounds σ hσ n T t ht ht0 k M).2.1 0).trans_le
        ((elementary_bounds σ hσ n T t ht ht0 k M).2.2.2.1 0)
    have hval : 0 < blackScholesRule σ t P W hW k :=
      (bsCall_pos hσ ht0 (k 0)).trans_le ((blackScholesRule_bounds hW hB.toIsPreBrownianReal k).1 0)
    change _ ≤ blackScholesRule σ t P W hW k / M.value t k
    rw [div_le_div_iff₀ (by positivity) hpos]
    rcases le_total 0 ((n : ℝ) + 1 - ε) with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_left hMv h0, mul_le_mul_of_nonneg_right h1 (by positivity :
        (0 : ℝ) ≤ 1 + ε)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h0) hpos.le, mul_pos hval (by positivity : 0 < 1 + ε)]

/-- The passage `ε → 0` in the lower bounds of the main theorem. -/
theorem ofReal_le_of_forall_eps {f : ℝ → ℝ} (hf : Continuous f) {F : ℝ≥0∞} {x : ℝ}
    (h : ∀ ε, 0 < ε → ENNReal.ofReal (f ((x - ε) / (1 + ε))) ≤ F) : ENNReal.ofReal (f x) ≤ F := by
  have h1 : Tendsto (fun ε : ℝ => (x - ε) / (1 + ε)) (𝓝[>] 0) (𝓝 x) := by
    have : ContinuousAt (fun ε : ℝ => (x - ε) / (1 + ε)) 0 :=
      (by fun_prop : ContinuousAt (fun ε : ℝ => x - ε) 0).div (by fun_prop) (by simp)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto (ENNReal.tendsto_ofReal ((hf.tendsto x).comp h1))
    (eventually_mem_nhdsWithin.mono h)

end

/-- **Main theorem.** Let `σ > 0` and `n ≥ 1`, let `0 < t_1 < ... < t_n < t_{n+1} = T`, and let `X` be the
class `J` of all full-surface models or the class `C` of those with continuous paths.

1. *Floor law.* If all `n + 1` European prices of an admissible `k` equal `c`, then the greatest lower
   bound of the American value over the models in `X` is `c`.
2. *Minimax factor.* `√(n + 1)` is the least value of `F_X(R)` over all European-only rules `R`.
3. It is attained by the root-sum-square rule `P_2`, which is a European-only rule.
4. The American values of one call in two models of `X` can differ by a factor arbitrarily close to
   `n + 1`, and by no more: the supremum of their ratio is `n + 1`.
5. *Black-Scholes rule.* For every standard Brownian motion `W`, the Black-Scholes American price
   `A_BS` is a European-only rule with `F_X(A_BS) = n + 1`. -/
theorem full_surface_minimax.{u, v} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (X : Set (FullSurfaceModel.{u} σ T)) (hX : X = classJ.{u} σ T ∨ X = classC.{u} σ T) :
    (∀ (k : Fin (n + 1) → ℝ) (c : ℝ), IsAdmissible k → (∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) →
      IsGLB ((fun M : FullSurfaceModel.{u} σ T => M.value t k) '' X) c) ∧
    IsLeast {F : ℝ≥0∞ | ∃ R : (Fin (n + 1) → ℝ) → ℝ, IsEuropeanRule R ∧ F = worstFactor X t R}
      (ENNReal.ofReal √((n : ℝ) + 1)) ∧
    (IsEuropeanRule (rootSumSquareRule σ t) ∧
      worstFactor X t (rootSumSquareRule σ t) = ENNReal.ofReal √((n : ℝ) + 1)) ∧
    valueSpread X t = (n : ℝ≥0∞) + 1 ∧
    (∀ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
      (hW : ∀ s, StronglyMeasurable (W s)), IsBrownianReal W P →
      IsEuropeanRule (blackScholesRule σ t P W hW) ∧
        worstFactor X t (blackScholesRule σ t P W hW) = (n : ℝ≥0∞) + 1) := by
  have hCX : classC.{u} σ T ⊆ X := by
    rcases hX with rfl | rfl
    · exact Set.subset_univ _
    · exact subset_rfl
  have hel := fun k (M : FullSurfaceModel.{u} σ T) => elementary_bounds σ hσ n T t ht ht0 k M
  have hvpos : ∀ k (M : FullSurfaceModel.{u} σ T), 0 < M.value t k := fun k M =>
    ((hel k M).2.1 0).trans_le ((hel k M).2.2.2.1 0)
  have hcpos : ∀ (k : Fin (n + 1) → ℝ) i, 0 < bsCall σ (t i : ℝ≥0) (k i) := fun k i =>
    bsCall_pos hσ (ht0.trans_le (ht.monotone (Fin.zero_le i))) _
  have hroot : IsEuropeanRule (rootSumSquareRule σ t) := fun k _ => Real.sqrt_pos.2
    (Finset.sum_pos (fun i _ => pow_pos (hcpos k i) 2) Finset.univ_nonempty)
  have hrootle : worstFactor X t (rootSumSquareRule σ t) ≤ ENNReal.ofReal (√((n : ℝ) + 1)) :=
    iSup₂_le fun k _ => iSup₂_le fun M _ => ENNReal.ofReal_le_ofReal
      (rootSumSquare_factor (hcpos k) (hel k M).2.2.2.1 (hel k M).2.2.2.2)
  have hle : ∀ (R : (Fin (n + 1) → ℝ) → ℝ) k, IsAdmissible k → ∀ M ∈ X,
      ENNReal.ofReal (max (R k / M.value t k) (M.value t k / R k)) ≤ worstFactor X t R :=
    fun R k hk M hM => le_iSup₂_of_le k hk (le_iSup₂_of_le M hM le_rfl)
  have hlower : ∀ R, IsEuropeanRule R →
      ENNReal.ofReal (√((n : ℝ) + 1)) ≤ worstFactor X t R := by
    intro R hR
    refine ofReal_le_of_forall_eps Real.continuous_sqrt fun ε hε => ?_
    obtain ⟨k, hk, M, hM, M', hM', hr⟩ := exists_floor_and_ceiling.{u} hσ hn ht ht0 htT hε
    set r := ((n : ℝ) + 1 - ε) / (1 + ε)
    have hR0 := hR k hk
    have hprod : r ≤ M'.value t k / R k * (R k / M.value t k) := by
      rwa [div_mul_div_cancel₀ hR0.ne']
    have h1 : √r ≤ R k / M.value t k ∨ √r ≤ M'.value t k / R k := by
      by_contra hcon
      push Not at hcon
      have h0 : 0 < R k / M.value t k := div_pos hR0 (hvpos k M)
      have h0' : 0 < M'.value t k / R k := div_pos (hvpos k M') hR0
      have hs : 0 < √r := h0.trans hcon.1
      have := mul_lt_mul'' hcon.2 hcon.1 h0'.le h0.le
      rw [Real.mul_self_sqrt (Real.sqrt_pos.1 hs).le] at this
      linarith
    rcases h1 with h1 | h1
    · exact (ENNReal.ofReal_le_ofReal (h1.trans (le_max_left _ _))).trans
        (hle R k hk M (hCX hM))
    · exact (ENNReal.ofReal_le_ofReal (h1.trans (le_max_right _ _))).trans
        (hle R k hk M' (hCX hM'))
  have hofn : ENNReal.ofReal ((n : ℝ) + 1) = (n : ℝ≥0∞) + 1 := by
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hrooteq := le_antisymm hrootle (hlower _ hroot)
  refine ⟨fun k c hk hc => ⟨?_, fun b hb => ?_⟩, ⟨⟨_, hroot, hrooteq.symm⟩, ?_⟩, ⟨hroot, hrooteq⟩,
    le_antisymm ?_ ?_, fun Ω _ P W hW hB => ⟨fun k _ => ?_, le_antisymm ?_ ?_⟩⟩
  · rintro _ ⟨M, -, rfl⟩
    exact (hc 0).symm.le.trans ((hel k M).2.2.2.1 0)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨M, hM, hMv⟩ := exists_value_le.{u} hσ hn ht ht0 htT hk hc hε
    exact (hb ⟨M, hCX hM, rfl⟩).trans hMv
  · rintro _ ⟨R, hR, rfl⟩
    exact hlower R hR
  · rw [← hofn]
    exact iSup₂_le fun k _ => iSup₂_le fun M _ => iSup₂_le fun M' _ => ENNReal.ofReal_le_ofReal
      (div_le_card (hel k M').2.2.2.1 (hvpos k M') (hel k M).2.2.2.2)
  · rw [← hofn]
    refine ofReal_le_of_forall_eps continuous_id fun ε hε => ?_
    obtain ⟨k, hk, M, hM, M', hM', hr⟩ := exists_floor_and_ceiling.{u} hσ hn ht ht0 htT hε
    exact (ENNReal.ofReal_le_ofReal hr).trans (le_iSup₂_of_le k hk
      (le_iSup₂_of_le M' (hCX hM') (le_iSup₂_of_le M (hCX hM) le_rfl)))
  · exact (hcpos k 0).trans_le ((blackScholesRule_bounds hW hB.toIsPreBrownianReal k).1 0)
  · rw [← hofn]
    refine iSup₂_le fun k _ => iSup₂_le fun M _ => ENNReal.ofReal_le_ofReal (max_le ?_ ?_)
    · exact div_le_card (hel k M).2.2.2.1 (hvpos k M)
        (blackScholesRule_bounds hW hB.toIsPreBrownianReal k).2
    · have hb := (blackScholesRule_bounds (σ := σ) (t := t) hW hB.toIsPreBrownianReal k).1
      exact div_le_card hb ((hcpos k 0).trans_le (hb 0)) (hel k M).2.2.2.2
  · rw [← hofn]
    refine ofReal_le_of_forall_eps continuous_id fun ε hε => ?_
    obtain ⟨k, c, hk, hc0, hc, hBS⟩ := exists_deep_strikes.{v} hσ ht ht0 hε
    obtain ⟨M, hM, hMv⟩ := exists_value_le.{u} hσ hn ht ht0 htT hk hc (mul_pos hε hc0)
    have h1 := hBS Ω _ P W hW hB.toIsPreBrownianReal
    have hv := hvpos k M
    have hB0 : 0 < blackScholesRule σ t P W hW k :=
      (hcpos k 0).trans_le ((blackScholesRule_bounds hW hB.toIsPreBrownianReal k).1 0)
    refine (ENNReal.ofReal_le_ofReal (le_trans ?_ (le_max_left _ _))).trans
      (hle _ k hk M (hCX hM))
    rw [id, div_le_div_iff₀ (by positivity) hv]
    rcases le_total 0 ((n : ℝ) + 1 - ε) with h0 | h0
    · nlinarith [mul_le_mul_of_nonneg_left hMv h0, mul_le_mul_of_nonneg_right h1 (by positivity :
        (0 : ℝ) ≤ 1 + ε)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h0) hv.le, mul_pos hB0 (by positivity : 0 < 1 + ε)]

end AmericanCallFullSurfaceMinimaxFactor
