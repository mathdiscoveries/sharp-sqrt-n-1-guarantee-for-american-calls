/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.RightExercise

/-!
# Exercise values when the European price is the exercise bound

Let `W` be a right-continuous version, up to a natural number `B`, of a law `Q` of dyadic paths with
the Black-Scholes laws as marginals. Let `0 < a ≤ T < B`, and let `κ` be a strike curve that is
continuous on `(0, ∞)` and has the same European price `c` at every time `s > 0`. Suppose that `c`
is an exercise bound of `Q` for `κ` on `[a, B]`. Then the payoffs at the dyadic times in `[a, B]`
form a martingale (`IsRightVersion.setIntegral_payoff_eq`). Now take a stopping time with values in
`[a, T]`. The payoffs at its dyadic approximations have uniformly small tails, by
`IsRightVersion.integral_tail_eq`, and in the limit exercise at the stopping time is worth exactly
`c` (`exercise_eq_of_rightVersion`).
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {Q : Measure (Dyadic₀ → ℝ)}
  {W : ℝ≥0 → Ω → ℝ} {Φ : Ω → Dyadic₀ → ℝ} {κ : ℝ≥0 → ℝ} {a : ℝ≥0} {B : ℕ} {T : ℝ≥0}

/-- With the European price as exercise bound, the payoffs at the dyadic times in `[a, B]` form a
martingale: over an event known at time `d`, the payoff at `d` and the payoff at the final
time `B` have the same integral. -/
theorem IsRightVersion.setIntegral_payoff_eq {σ c : ℝ} (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hstar : IsExerciseBound κ a B c Q)
    (hprice : ∀ s : ℝ≥0, 0 < s → bsCall σ s (κ s) = c) (ha0 : 0 < a) {d : Dyadic₀}
    (hd : a ≤ d.1 ∧ d.1 ≤ B) {C : Set Ω} (hC : MeasurableSet[(pathAlg d).comap Φ] C) :
    ∫ ω in C, max (W d.1 ω - κ d.1) 0 ∂P = ∫ ω in C, max (W B ω - κ B) 0 ∂P := by
  let e : Dyadic₀ := ⟨B, 0, B, by simp⟩
  have hde : d ≤ e := hd.2
  have hC' : MeasurableSet C := comap_pathAlg_le h _ _ hC
  have hi1 := h.integrable_payoff hlaw hd.2 (κ d.1)
  have hi2 : Integrable (fun ω => max (W B ω - κ B) 0) P :=
    h.integrable_payoff hlaw (d := e) le_rfl (κ e.1)
  have hval : ∀ f : Dyadic₀, a ≤ f.1 → f.1 ≤ B → ∫ ω, max (W f.1 ω - κ f.1) 0 ∂P = c :=
    fun f h1 h2 => by
      rw [← hprice f.1 (lt_of_lt_of_le ha0 h1)]
      exact (h.hasLaw_dyadic hlaw h2).integral_comp (f := fun y : ℝ => max (y - κ f.1) 0)
        (by fun_prop)
  have hv1 := hval d hd.1 hd.2
  have hv2 : ∫ ω, max (W B ω - κ B) 0 ∂P = c := hval e (hd.1.trans hd.2) le_rfl
  have key : ∀ A : Set Ω, MeasurableSet[(pathAlg d).comap Φ] A →
      ∫ ω in A, max (W d.1 ω - κ d.1) 0 ∂P + ∫ ω in Aᶜ, max (W B ω - κ B) 0 ∂P ≤ c := by
    intro A hA
    have hA' : MeasurableSet A := comap_pathAlg_le h _ _ hA
    have := h.sum_exercise_le hstar ![d, e]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      (by intro i; fin_cases i; exacts [hd, ⟨hd.1.trans hd.2, le_rfl⟩]) ![A, Aᶜ]
      (by
        intro i; fin_cases i
        · exact hA
        · exact MeasurableSpace.comap_mono (pathAlg_mono hde) _
            (@MeasurableSet.compl _ _ ((pathAlg d).comap Φ) hA))
      (by
        intro i j hij; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact disjoint_compl_right
        · exact disjoint_compl_left
        · exact absurd rfl hij)
    rw [Fin.sum_univ_two] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [integral_indicator hA', integral_indicator hA'.compl] at this
  have h1 := key C hC
  have h2 := key Cᶜ (@MeasurableSet.compl _ _ ((pathAlg d).comap Φ) hC)
  rw [compl_compl] at h2
  have h3 := integral_add_compl hC' hi1
  have h4 := integral_add_compl hC' hi2
  linarith

/-- The payoff at the dyadic approximation of a stopping time and the payoff at the final time have the
same integral over the event that the former is above a level `L`. This controls the tails of the payoffs
at all approximations by the single payoff at the final time. -/
theorem IsRightVersion.integral_tail_eq {σ c : ℝ} (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hstar : IsExerciseBound κ a B c Q)
    (hprice : ∀ s : ℝ≥0, 0 < s → bsCall σ s (κ s) = c) (ha0 : 0 < a) (hT : T < B) (haT : a ≤ T)
    {τ : Ω → Set.Iic T}
    (hτ : IsStoppingTime (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0))
      (h.stronglyMeasurable hT)) (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))))
    (ha : ∀ ω, a ≤ (τ ω : ℝ≥0)) (n : ℕ) (L : ℝ) :
    ∫ ω, {ω | L < max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0}.indicator
        (fun ω => max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0) ω ∂P =
      ∫ ω, {ω | L < max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0}.indicator
        (fun ω => max (W B ω - κ B) 0) ω ∂P := by
  let Z : Ω → ℝ := fun ω => max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0
  let Y : Ω → ℝ := fun ω => max (W B ω - κ B) 0
  let e : Dyadic₀ := ⟨B, 0, B, by simp⟩
  have hYi : Integrable Y P := h.integrable_payoff hlaw (d := e) le_rfl (κ e.1)
  change ∫ ω, {ω | L < Z ω}.indicator Z ω ∂P = ∫ ω, {ω | L < Z ω}.indicator Y ω ∂P
  let F : Fin (B * 2 ^ n + 1) → Set Ω := fun i =>
    gridEvent τ n i ∩ {ω | L < max (W (gridTime a n i).1 ω - κ (gridTime a n i).1) 0}
  have hb := fun i : Fin (B * 2 ^ n + 1) => gridTime_mem (n := n) haT hT i.2
  have hF : ∀ i : Fin (B * 2 ^ n + 1),
      MeasurableSet[(pathAlg (gridTime a n i)).comap Φ] (F i) := fun i => by
    refine @MeasurableSet.inter _ ((pathAlg _).comap Φ) _ _
      (measurableSet_gridEvent h hT hτ (Subtype.coe_le_coe.1 (hb i).2)) ?_
    refine ⟨{x | L < max (x (gridTime a n i) - κ (gridTime a n i).1) 0}, ?_, ?_⟩
    · exact (((measurable_coord le_rfl).sub_const _).max measurable_const) measurableSet_Ioi
    · ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, h.eq_dyadic _ (hb i).2 ω]
  have hsplit : ∀ (f : Dyadic₀ → Ω → ℝ) (ω : Ω), {ω | L < Z ω}.indicator
      (fun ω => f (dyadicCeil n (τ ω)) ω) ω =
      ∑ i : Fin (B * 2 ^ n + 1), (F i).indicator (f (gridTime a n i)) ω := by
    intro f ω
    have hs := sum_grid ha hT n (fun d => {ω | L < max (W d.1 ω - κ d.1) 0}.indicator (f d)) ω
    refine Eq.trans ?_ (hs.symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Z]
    · rw [Set.indicator_indicator]
  have e1 : ∀ ω, {ω | L < Z ω}.indicator Z ω = ∑ i : Fin (B * 2 ^ n + 1),
      (F i).indicator (fun ω => max (W (gridTime a n i).1 ω - κ (gridTime a n i).1) 0) ω :=
    hsplit fun d ω => max (W d.1 ω - κ d.1) 0
  have e2 : ∀ ω, {ω | L < Z ω}.indicator Y ω = ∑ i : Fin (B * 2 ^ n + 1),
      (F i).indicator Y ω := hsplit fun _ => Y
  have hFm := fun i => comap_pathAlg_le h _ _ (hF i)
  simp_rw [e1, e2]
  rw [integral_finsetSum _ fun i _ => (h.integrable_payoff hlaw (hb i).2 _).indicator (hFm i),
    integral_finsetSum _ fun i _ => hYi.indicator (hFm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hFm i), integral_indicator (hFm i)]
  exact h.setIntegral_payoff_eq hlaw hstar hprice ha0 (hb i) (hF i)

/-- **Exercise value of all stopping times.** If the exercise bound under `Q` is the common European
price `c`, then exercise of the right-continuous version at any stopping time with values in `[a, T]` is
worth exactly `c`. The payoffs at the dyadic approximations have mean `c`, and for `R > 0` their
parts above `R ^ 2` have mean at most `(S + c) / R`, where `S` is the second moment of the
payoff at the final time. -/
theorem exercise_eq_of_rightVersion {σ c : ℝ} [IsProbabilityMeasure P]
    (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hstar : IsExerciseBound κ a B c Q)
    (hprice : ∀ s : ℝ≥0, 0 < s → bsCall σ s (κ s) = c)
    (hκ : ContinuousOn κ (Set.Ioi 0)) (ha0 : 0 < a) (hT : T < B) (haT : a ≤ T) {τ : Ω → Set.Iic T}
    (hτ : IsStoppingTime (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0))
      (h.stronglyMeasurable hT)) (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))))
    (ha : ∀ ω, a ≤ (τ ω : ℝ≥0)) :
    ∫ ω, max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0 ∂P = c := by
  obtain ⟨hint, hle⟩ := exercise_le_of_rightVersion h hlaw hstar hκ ha0 hT haT hτ ha
  refine le_antisymm hle ?_
  have hn := h.exercise_ceil_le hlaw hstar hT haT hτ ha
  have hlim := fun ω => h.tendsto_payoff hκ ω (lt_of_lt_of_le ha0 (ha ω))
  set Z : ℕ → Ω → ℝ := fun n ω => max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0
    with hZ
  set Z' : Ω → ℝ := fun ω => max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0
  set Y : Ω → ℝ := fun ω => max (W B ω - κ B) 0
  have hZ0 : ∀ n ω, 0 ≤ Z n ω := fun n ω => le_max_right _ _
  let e : Dyadic₀ := ⟨B, 0, B, by simp⟩
  have hle : HasLaw (W B) (bsLaw σ B) P := h.hasLaw_dyadic hlaw (d := e) le_rfl
  have hYi : Integrable Y P := h.integrable_payoff hlaw (d := e) le_rfl (κ e.1)
  have hY2 : Integrable (fun ω => Y ω ^ 2) P := by
    refine hle.integrable_comp (f := fun y : ℝ => (max (y - κ B) 0) ^ 2) ?_
    refine Integrable.mono' (((integrable_sq_bsLaw σ B).const_mul 2).add
      (integrable_const (2 * κ B ^ 2))) (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    rcases le_total (y - κ B) 0 with hy | hy
    · rw [max_eq_right hy]; nlinarith [sq_nonneg y, sq_nonneg (κ B)]
    · rw [max_eq_left hy]; nlinarith [sq_nonneg (y + κ B)]
  set S : ℝ := ∫ ω, Y ω ^ 2 ∂P
  have hpart : ∀ (n : ℕ) (L : ℝ), ∫ ω, {ω | L < Z n ω}.indicator (Z n) ω ∂P =
      ∫ ω, {ω | L < Z n ω}.indicator Y ω ∂P :=
    h.integral_tail_eq hlaw hstar hprice ha0 hT haT hτ ha
  have hYc : ∫ ω, Y ω ∂P = c := by
    rw [← hprice B (lt_of_lt_of_le ha0 (haT.trans hT.le))]
    exact hle.integral_comp (f := fun y : ℝ => max (y - κ B) 0) (by fun_prop)
  have hZc : ∀ n, ∫ ω, Z n ω ∂P = c := fun n => by
    have := hpart n (-1)
    have huniv : {ω | (-1 : ℝ) < Z n ω} = Set.univ :=
      Set.eq_univ_of_forall fun ω => lt_of_lt_of_le (by norm_num) (hZ0 n ω)
    rw [huniv, Set.indicator_univ, Set.indicator_univ, hYc] at this
    exact this
  have hc0 : 0 ≤ c := hYc ▸ integral_nonneg fun ω => le_max_right _ _
  have hbound : ∀ R : ℝ, 0 < R → c ≤ ∫ ω, Z' ω ∂P + (S + c) / R := by
    intro R hR
    have hmain : ∀ n, c ≤ ∫ ω, min (Z n ω) (R ^ 2) ∂P + (S + c) / R := by
      intro n
      have hmeas : NullMeasurableSet {ω | R ^ 2 < Z n ω} P :=
        nullMeasurableSet_lt aemeasurable_const (hn n).1.aemeasurable
      have hmi : Integrable (fun ω => min (Z n ω) (R ^ 2)) P :=
        (hn n).1.inf (integrable_const _)
      have h1 : ∫ ω, Z n ω ∂P ≤ ∫ ω, min (Z n ω) (R ^ 2) ∂P +
          ∫ ω, {ω | R ^ 2 < Z n ω}.indicator (Z n) ω ∂P := by
        rw [← integral_add hmi ((hn n).1.indicator₀ hmeas)]
        refine integral_mono (hn n).1 (hmi.add ((hn n).1.indicator₀ hmeas)) fun ω => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with hω
        · have : 0 ≤ min (Z n ω) (R ^ 2) := le_min (hZ0 n ω) (by positivity)
          linarith
        · rw [min_eq_left (not_lt.1 hω)]; linarith
      have h2 : ∫ ω, {ω | R ^ 2 < Z n ω}.indicator Y ω ∂P ≤ (S + c) / R := by
        have : (S + c) / R = ∫ ω, (Y ω ^ 2 / R + Z n ω / R) ∂P := by
          rw [integral_add (hY2.div_const R) ((hn n).1.div_const R), integral_div, integral_div, hZc n]
          ring
        rw [this]
        refine integral_mono (hYi.indicator₀ hmeas)
          ((hY2.div_const R).add ((hn n).1.div_const R)) fun ω => ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        have hz := hZ0 n ω
        split_ifs with hω
        · rw [← add_div, le_div_iff₀ hR]
          nlinarith [sq_nonneg (Y ω - R), sq_nonneg (Y ω), sq_nonneg R]
        · exact add_nonneg (by positivity) (div_nonneg hz hR.le)
      rw [hZc n, hpart n] at h1
      linarith
    have ht : Tendsto (fun n => ∫ ω, min (Z n ω) (R ^ 2) ∂P) atTop
        (𝓝 (∫ ω, min (Z' ω) (R ^ 2) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => R ^ 2)
        (fun n => ((hn n).1.inf (integrable_const _)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => (hlim ω).min tendsto_const_nhds)
      rw [Real.norm_of_nonneg (le_min (hZ0 n ω) (by positivity))]
      exact min_le_right _ _
    have h3 := ge_of_tendsto' (ht.add_const ((S + c) / R)) hmain
    have h4 : ∫ ω, min (Z' ω) (R ^ 2) ∂P ≤ ∫ ω, Z' ω ∂P :=
      integral_mono (hint.inf (integrable_const _)) hint fun ω => min_le_left _ _
    linarith
  have hR : Tendsto (fun R : ℝ => ∫ ω, Z' ω ∂P + (S + c) / R) atTop (𝓝 (∫ ω, Z' ω ∂P + 0)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).const_add _
  rw [add_zero] at hR
  exact ge_of_tendsto hR ((eventually_gt_atTop 0).mono hbound)

end

end AmericanCallFullSurfaceMinimaxFactor
