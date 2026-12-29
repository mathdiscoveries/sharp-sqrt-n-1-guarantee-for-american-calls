/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.RightVersion

/-!
# Exercise at stopping times

Let `0 < a ≤ T < B`, where `B` is a natural number, and let `κ` be a strike curve that is continuous
on `(0, ∞)`. This file carries an exercise bound on `[a, B]` of a law `Q` of dyadic paths, with the
Black-Scholes laws as marginals, over to all stopping times with values in `[a, T]` of a
right-continuous version `W` of it. For such a stopping time `τ`, let `τ_n` be the first multiple of
`2 ^ (-n)` strictly after `τ`. The bound for `Q` applies to `τ_n`, and `n → ∞` gives the bound for
`τ` by right-continuity and Fatou's lemma (`exercise_le_of_rightVersion`).
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {Q : Measure (Dyadic₀ → ℝ)}
  {W : ℝ≥0 → Ω → ℝ} {Φ : Ω → Dyadic₀ → ℝ} {κ : ℝ≥0 → ℝ} {a b : ℝ≥0} {D : ℝ}

/-- The exercise bound for disjoint events of the sample space in place of randomised rules on the
path space. Preimages of events on the path space can be disjoint when the events are not, so the
proof first makes these disjoint. -/
theorem IsRightVersion.sum_exercise_le (h : IsRightVersion P Q b W Φ)
    (hstar : IsExerciseBound κ a b D Q) {M : ℕ} (s : Fin M → Dyadic₀) (hs : Monotone s)
    (hsab : ∀ i, a ≤ (s i).1 ∧ (s i).1 ≤ b) (E : Fin M → Set Ω)
    (hE : ∀ i, MeasurableSet[(pathAlg (s i)).comap Φ] (E i)) (hdis : Pairwise fun i j =>
      Disjoint (E i) (E j)) :
    ∑ i, ∫ ω, (E i).indicator (fun ω => max (W (s i).1 ω - κ (s i).1) 0) ω ∂P ≤ D := by
  choose A hA hAE using hE
  let A' : Fin M → Set (Dyadic₀ → ℝ) := fun i => A i \ ⋃ j ∈ Finset.univ.filter (· < i), A j
  have hA' : ∀ i, MeasurableSet[pathAlg (s i)] (A' i) := fun i =>
    @MeasurableSet.diff _ (pathAlg (s i)) _ _ (hA i)
      (@Finset.measurableSet_biUnion _ _ (pathAlg (s i)) _ _ fun j hj =>
        pathAlg_mono (hs (Finset.mem_filter.1 hj).2.le) _ (hA j))
  have hpre : ∀ i, Φ ⁻¹' A' i = E i := fun i => by
    ext ω
    simp only [A', Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, not_exists]
    have hiff : ∀ j, Φ ω ∈ A j ↔ ω ∈ E j := fun j => by rw [← hAE j]; rfl
    simp only [hiff]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun j hj hx' =>
      Set.disjoint_left.1 (hdis hj.ne) hx' hx⟩⟩
  have hdis' : ∀ i j x, x ∈ A' i → x ∈ A' j → i = j := by
    intro i j x hi hj
    simp only [A', Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      not_exists] at hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact absurd hi.1 (hj.2 i hij)
    · exact hij
    · exact absurd hj.1 (hi.2 j hij)
  have key := hstar M s (fun i => (A' i).indicator fun _ => 1) hs hsab
    (fun i => measurable_const.indicator (hA' i))
    (fun i x => Set.indicator_nonneg (fun _ _ => zero_le_one) x) (fun x => by
      classical
      by_cases hx : ∃ i, x ∈ A' i
      · obtain ⟨i, hi⟩ := hx
        rw [Finset.sum_eq_single i (fun j _ hj => Set.indicator_of_notMem
          (fun hj' => hj (hdis' j i x hj' hi)) _) (by simp)]
        simp [hi]
      · push Not at hx
        simp [hx])
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) key
  have hΦ := h.measurePreserving
  rw [← hΦ.map_eq, integral_map hΦ.measurable.aemeasurable]
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hiff : Φ ω ∈ A' i ↔ ω ∈ E i := by rw [← hpre i]; rfl
    by_cases hω : ω ∈ E i
    · simp [Set.indicator_of_mem, hω, hiff.2 hω, h.eq_dyadic (s i) (hsab i).2 ω]
    · simp [Set.indicator_of_notMem, hω, mt hiff.1 hω]
  · exact ((((measurable_pi_apply (s i)).sub_const _).max measurable_const).mul
      (measurable_const.indicator (pathAlg_le _ _ (hA' i)))).aestronglyMeasurable

variable {B : ℕ} {T : ℝ≥0}

/-- The event that a stopping time is before the dyadic time `d` is decided by the dyadic path up to
`d`. The strict inequality lets the proof write this event as a countable union over earlier
times. -/
theorem IsRightVersion.measurableSet_lt (h : IsRightVersion P Q B W Φ) (hT : T < B)
    {τ : Ω → Set.Iic T}
    (hτ : IsStoppingTime (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0))
      (h.stronglyMeasurable hT)) (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))))
    {d : Dyadic₀} (hd : d.1 ≤ B) :
    MeasurableSet[(pathAlg d).comap Φ] {ω | (τ ω : ℝ≥0) < d.1} := by
  have he : {ω | (τ ω : ℝ≥0) < d.1} = ⋃ (e : Dyadic₀) (_ : e < d),
      {ω | τ ω ≤ (⟨min e.1 T, min_le_right _ _⟩ : Set.Iic T)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    constructor
    · intro hlt
      obtain ⟨n, hn⟩ := (((tendsto_dyadicCeil (τ ω : ℝ≥0)).mono_right
        nhdsWithin_le_nhds).eventually_lt_const hlt).exists
      exact ⟨dyadicCeil n (τ ω), hn, le_min (lt_dyadicCeil _ _).le (τ ω).2⟩
    · rintro ⟨e, he, hle⟩
      exact lt_of_le_of_lt (le_trans hle (min_le_left _ _)) he
  rw [he]
  refine @MeasurableSet.iUnion _ _ ((pathAlg d).comap Φ) _ _ fun e =>
    @MeasurableSet.iUnion _ _ ((pathAlg d).comap Φ) _ _ fun hed => ?_
  have hlt : ((⟨min e.1 T, min_le_right _ _⟩ : Set.Iic T) : ℝ≥0) < d.1 :=
    lt_of_le_of_lt (min_le_left e.1 T) hed
  refine h.natural_le hT _ hlt hd _ ?_
  have := hτ ⟨min e.1 T, min_le_right _ _⟩
  simpa only [WithTop.coe_le_coe] using this

/-- The `i`-th multiple of `2 ^ (-n)`, moved up to the first dyadic exercise time where needed. -/
noncomputable def gridTime (a : ℝ≥0) (n i : ℕ) : Dyadic₀ :=
  max ⟨(i : ℝ≥0) / 2 ^ n, n, i, rfl⟩ (dyadicCeil n a)

/-- The event that the dyadic approximation of the stopping time is the `i`-th multiple of
`2 ^ (-n)`. -/
def gridEvent (τ : Ω → Set.Iic T) (n i : ℕ) : Set Ω :=
  {ω | ⌊2 ^ n * ((τ ω : Set.Iic T) : ℝ≥0)⌋₊ + 1 = i}

theorem gridTime_of_mem {τ : Ω → Set.Iic T} (ha : ∀ ω, a ≤ (τ ω : ℝ≥0)) {n i : ℕ} {ω : Ω}
    (hω : ω ∈ gridEvent τ n i) : gridTime a n i = dyadicCeil n (τ ω) := by
  have : (⟨(i : ℝ≥0) / 2 ^ n, n, i, rfl⟩ : Dyadic₀) = dyadicCeil n (τ ω) := by
    have hω' : ⌊2 ^ n * ((τ ω : Set.Iic T) : ℝ≥0)⌋₊ + 1 = i := hω
    simp only [dyadicCeil, hω']
  rw [gridTime, this]
  exact max_eq_left (dyadicCeil_mono n (ha ω))

theorem measurableSet_gridEvent (h : IsRightVersion P Q B W Φ) (hT : T < B) {τ : Ω → Set.Iic T}
    (hτ : IsStoppingTime (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0))
      (h.stronglyMeasurable hT)) (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))))
    {n i : ℕ} (hi : gridTime a n i ≤ ⟨B, 0, B, by simp⟩) :
    MeasurableSet[(pathAlg (gridTime a n i)).comap Φ] (gridEvent τ n i) := by
  rcases i with _ | i
  · have : gridEvent τ n 0 = ∅ := by ext ω; simp [gridEvent]
    rw [this]; exact @MeasurableSet.empty _ ((pathAlg _).comap Φ)
  have hle : ∀ j ≤ i + 1, (⟨(j : ℝ≥0) / 2 ^ n, n, j, rfl⟩ : Dyadic₀) ≤ gridTime a n (i + 1) :=
    fun j hj => le_max_of_le_left (by
      rw [← Subtype.coe_le_coe]
      have : (j : ℝ≥0) ≤ ((i + 1 : ℕ) : ℝ≥0) := by exact_mod_cast hj
      simp only
      gcongr)
  have hm : ∀ j ≤ i + 1, MeasurableSet[(pathAlg (gridTime a n (i + 1))).comap Φ]
      {ω | (τ ω : ℝ≥0) < (j : ℝ≥0) / 2 ^ n} := fun j hj =>
    MeasurableSpace.comap_mono (pathAlg_mono (hle j hj)) _
      (h.measurableSet_lt hT hτ (d := ⟨(j : ℝ≥0) / 2 ^ n, n, j, rfl⟩)
        (Subtype.coe_le_coe.2 ((hle j hj).trans hi)))
  have he : gridEvent τ n (i + 1) = {ω | (τ ω : ℝ≥0) < ((i + 1 : ℕ) : ℝ≥0) / 2 ^ n} \
      {ω | (τ ω : ℝ≥0) < (i : ℝ≥0) / 2 ^ n} := by
    ext ω
    have hiff : ∀ j : ℕ, (τ ω : ℝ≥0) < (j : ℝ≥0) / 2 ^ n ↔
        ⌊2 ^ n * ((τ ω : Set.Iic T) : ℝ≥0)⌋₊ < j := fun j => by
      rw [Nat.floor_lt (by positivity), lt_div_iff₀ (by positivity), mul_comm]
    simp only [gridEvent, Set.mem_ofPred_eq, Set.mem_sdiff, hiff]
    omega
  rw [he]
  exact @MeasurableSet.diff _ ((pathAlg _).comap Φ) _ _ (hm _ le_rfl) (hm i (by omega))

/-- The value of a process at the dyadic approximation of the stopping time, as a finite sum. -/
theorem sum_grid {τ : Ω → Set.Iic T} (ha : ∀ ω, a ≤ (τ ω : ℝ≥0)) (hT : T < B) (n : ℕ)
    (f : Dyadic₀ → Ω → ℝ) (ω : Ω) :
    ∑ i : Fin (B * 2 ^ n + 1), (gridEvent τ n i).indicator (f (gridTime a n i)) ω =
      f (dyadicCeil n (τ ω)) ω := by
  have hlt : ⌊2 ^ n * ((τ ω : Set.Iic T) : ℝ≥0)⌋₊ + 1 < B * 2 ^ n + 1 := by
    have : ⌊2 ^ n * ((τ ω : Set.Iic T) : ℝ≥0)⌋₊ < B * 2 ^ n := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      rw [mul_comm]
      gcongr
      exact lt_of_le_of_lt (τ ω).2 hT
    omega
  have hmem : ω ∈ gridEvent τ n (⟨_, hlt⟩ : Fin (B * 2 ^ n + 1)) := rfl
  rw [Finset.sum_eq_single ⟨_, hlt⟩ (fun j _ hj => Set.indicator_of_notMem (fun hj' => hj ?_) _)
    (by simp), Set.indicator_of_mem hmem, gridTime_of_mem ha hmem]
  exact Fin.ext (Eq.symm hj')

theorem gridTime_mem (haT : a ≤ T) (hT : T < B) {n i : ℕ} (hi : i < B * 2 ^ n + 1) :
    a ≤ (gridTime a n i).1 ∧ (gridTime a n i).1 ≤ B := by
  refine ⟨(lt_dyadicCeil n a).le.trans (Subtype.coe_le_coe.2 (le_max_right _ _)), ?_⟩
  have h1 : (⟨(i : ℝ≥0) / 2 ^ n, n, i, rfl⟩ : Dyadic₀) ≤ ⟨B, 0, B, by simp⟩ := by
    rw [← Subtype.coe_le_coe]
    simp only
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast Nat.lt_succ_iff.1 hi
  exact Subtype.coe_le_coe.2 (max_le h1
    (Subtype.coe_le_coe.1 (dyadicCeil_le_nat n (lt_of_le_of_lt haT hT))))

theorem gridTime_mono (a : ℝ≥0) (n : ℕ) : Monotone (gridTime a n) := fun i j hij =>
  max_le_max (by rw [← Subtype.coe_le_coe]; simp only; gcongr) le_rfl

theorem IsRightVersion.integrable_payoff {σ : ℝ} (h : IsRightVersion P Q b W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) {d : Dyadic₀} (hd : d.1 ≤ b) (x : ℝ) :
    Integrable (fun ω => max (W d.1 ω - x) 0) P :=
  (h.hasLaw_dyadic hlaw hd).integrable_comp
    (AmericanCallFullSurfaceMinimaxFactor.integrable_payoff σ _ x)

/-- The exercise bound at the dyadic approximation of a stopping time. -/
theorem IsRightVersion.exercise_ceil_le {σ : ℝ} (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hstar : IsExerciseBound κ a B D Q)
    (hT : T < B) (haT : a ≤ T) {τ : Ω → Set.Iic T}
    (hτ : IsStoppingTime (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0))
      (h.stronglyMeasurable hT)) (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))))
    (ha : ∀ ω, a ≤ (τ ω : ℝ≥0)) (n : ℕ) :
    Integrable (fun ω => max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0) P ∧
      ∫ ω, max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0 ∂P ≤ D := by
  have hb := fun i : Fin (B * 2 ^ n + 1) => gridTime_mem (n := n) haT hT i.2
  have hE := fun i : Fin (B * 2 ^ n + 1) => measurableSet_gridEvent (a := a) (n := n) (i := i) h hT hτ
    (Subtype.coe_le_coe.1 (hb i).2)
  have hint := fun i : Fin (B * 2 ^ n + 1) =>
    (h.integrable_payoff hlaw (hb i).2 (κ (gridTime a n i).1)).indicator
      (comap_pathAlg_le h _ _ (hE i))
  have hsum := sum_grid ha hT n (fun d ω => max (W d.1 ω - κ d.1) 0)
  constructor
  · exact (integrable_finsetSum Finset.univ fun i _ => hint i).congr (ae_of_all _ hsum)
  · rw [← integral_congr_ae (ae_of_all _ hsum), integral_finsetSum _ fun i _ => hint i]
    refine h.sum_exercise_le hstar (fun i : Fin (B * 2 ^ n + 1) => gridTime a n i)
      (fun i j hij => gridTime_mono a n hij) hb _ hE fun i j hij => ?_
    refine Set.disjoint_left.2 fun ω hi hj => hij (Fin.ext ?_)
    exact Eq.trans (Eq.symm hi) hj

/-- The payoffs at the dyadic approximations converge to the payoff at the stopping time. -/
theorem IsRightVersion.tendsto_payoff (h : IsRightVersion P Q b W Φ)
    (hκ : ContinuousOn κ (Set.Ioi 0)) (ω : Ω) {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n => max (W (dyadicCeil n t).1 ω - κ (dyadicCeil n t).1) 0) atTop
      (𝓝 (max (W t ω - κ t) 0)) := by
  have hc := ((hκ.continuousAt (Ioi_mem_nhds ht)).tendsto).comp
    ((tendsto_dyadicCeil t).mono_right nhdsWithin_le_nhds)
  exact ((h.tendsto_ceil ω t).sub hc).max tendsto_const_nhds

/-- **Exercise bound for all stopping times.** If exercise at dyadic times is worth at most `D` under
`Q`, exercise of the right-continuous version at a stopping time with values in `[a, T]` is worth at
most `D`. -/
theorem exercise_le_of_rightVersion {σ : ℝ} (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hstar : IsExerciseBound κ a B D Q)
    (hκ : ContinuousOn κ (Set.Ioi 0)) (ha0 : 0 < a) (hT : T < B) (haT : a ≤ T) {τ : Ω → Set.Iic T}
    (hτ : IsStoppingTime (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0))
      (h.stronglyMeasurable hT)) (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))))
    (ha : ∀ ω, a ≤ (τ ω : ℝ≥0)) :
    Integrable (fun ω => max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0) P ∧
      ∫ ω, max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0 ∂P ≤ D := by
  have hn := h.exercise_ceil_le hlaw hstar hT haT hτ ha
  have hlim := fun ω => h.tendsto_payoff hκ ω (lt_of_lt_of_le ha0 (ha ω))
  have hae : AEStronglyMeasurable (fun ω => max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hn n).1.aestronglyMeasurable)
      (ae_of_all _ hlim)
  have hD : 0 ≤ D := (integral_nonneg fun ω => le_max_right _ _).trans (hn 0).2
  have hl : ∫⁻ ω, ENNReal.ofReal (max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0) ∂P ≤
      ENNReal.ofReal D := by
    calc _ = ∫⁻ ω, liminf (fun n => ENNReal.ofReal
          (max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0)) atTop ∂P :=
          lintegral_congr fun ω => ((ENNReal.tendsto_ofReal (hlim ω)).liminf_eq).symm
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal
          (max (W (dyadicCeil n (τ ω)).1 ω - κ (dyadicCeil n (τ ω)).1) 0) ∂P) atTop :=
          lintegral_liminf_le' fun n => (hn n).1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal D := by
          refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
          obtain ⟨n, hcn⟩ := hc.exists
          refine hcn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hn n).1 (ae_of_all _ fun ω => le_max_right _ _)]
          exact ENNReal.ofReal_le_ofReal (hn n).2
  have hint : Integrable (fun ω => max (W (τ ω : ℝ≥0) ω - κ (τ ω : ℝ≥0)) 0) P :=
    (lintegral_ofReal_ne_top_iff_integrable hae (ae_of_all _ fun ω => le_max_right _ _)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hl)
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => le_max_right _ _)] at hl
  exact (ENNReal.ofReal_le_ofReal_iff hD).1 hl

end

end AmericanCallFullSurfaceMinimaxFactor
