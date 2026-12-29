/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Curve
public import AmericanCallFullSurfaceMinimaxFactor.DeepStrikeOverlap
public import AmericanCallFullSurfaceMinimaxFactor.EqualPrice

/-!
# Deep strikes in the Black-Scholes model

Let `σ > 0` and `0 < t_1 < ... < t_{n+1}`. For every `ε > 0` there is an admissible strike vector
with equal European prices `c > 0` such that the Black-Scholes American price is at least
`(n + 1 - ε) * c` (`exists_deep_strikes`). The exercise rule is `firstAbove`: exercise at the first
date at which the price is above the strike. It collects the payoffs of all dates, except where two
dates are both above their strikes, and for deep strikes these overlaps are small.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section
universe v
variable {σ : ℝ} {T : ℝ≥0} {n : ℕ}

open Classical in
/-- The rule "exercise at the first date at which the price is above the strike", with the last date
when there is none. -/
noncomputable def firstAbove {Ω : Type v} (M : Set.Iic T → Ω → ℝ) (t : Fin (n + 1) → Set.Iic T)
    (k : Fin (n + 1) → ℝ) (ω : Ω) : Fin (n + 1) :=
  if h : ∃ i, k i < M (t i) ω then Fin.find (fun i => k i < M (t i) ω) h else Fin.last n

/-- The rule `firstAbove` may be used in the supremum that defines the American value. -/
theorem isExerciseRule_firstAbove {Ω : Type v} {m : MeasurableSpace Ω}
    (𝓕 : Filtration (Set.Iic T) m) (M : Set.Iic T → Ω → ℝ) (hM : StronglyAdapted 𝓕 M)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (k : Fin (n + 1) → ℝ) :
    IsExerciseRule 𝓕 t (firstAbove M t k) := by
  classical
  intro r
  have hA : ∀ i, t i ≤ r → MeasurableSet[𝓕 r] {ω | k i < M (t i) ω} := fun i hi =>
    𝓕.mono hi _ (measurableSet_lt measurable_const (hM (t i)).measurable)
  have hset : {ω | ((t (firstAbove M t k ω) : Set.Iic T) : WithTop (Set.Iic T)) ≤ r} =
      (⋃ i, ⋃ (_ : t i ≤ r), {ω | k i < M (t i) ω}) ∪ {_ω | t (Fin.last n) ≤ r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, Set.mem_union, Set.mem_iUnion, exists_prop]
    by_cases h : ∃ i, k i < M (t i) ω
    · rw [firstAbove, dite_eq_left h]
      constructor
      · exact fun hle => Or.inl ⟨_, hle, Fin.find_spec h⟩
      · rintro (⟨i, hi, hi'⟩ | hl)
        · exact (ht.monotone (not_lt.1 fun hlt => Fin.find_min h hlt hi')).trans hi
        · exact (ht.monotone (Fin.le_last _)).trans hl
    · rw [firstAbove, dite_eq_right h]
      exact ⟨Or.inr, fun h' => h'.elim (fun ⟨i, _, hi⟩ => (h ⟨i, hi⟩).elim) id⟩
  rw [hset]
  exact (MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi => hA i hi).union
    (MeasurableSet.const _)

/-- The payoff of `firstAbove` is at least the sum of the payoffs of all dates less the overlaps. -/
theorem payoff_firstAbove_ge {Ω : Type v} (M : Set.Iic T → Ω → ℝ) (t : Fin (n + 1) → Set.Iic T)
    (k : Fin (n + 1) → ℝ) (ω : Ω) :
    ∑ i, (max (M (t i) ω - k i) 0 - ∑ l, if l < i then
        (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) ≤
      max (M (t (firstAbove M t k ω)) ω - k (firstAbove M t k ω)) 0 := by
  classical
  have hterm : ∀ i l : Fin (n + 1), 0 ≤ if l < i then
      (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0 := fun i l => by
    split_ifs <;> first | exact le_max_right _ _ | exact le_rfl
  by_cases h : ∃ i, k i < M (t i) ω
  · have hf : firstAbove M t k ω = Fin.find (fun i => k i < M (t i) ω) h := by
      rw [firstAbove, dite_eq_left h]
    have h1 : k (firstAbove M t k ω) < M (t (firstAbove M t k ω)) ω := by
      rw [hf]; exact Fin.find_spec h
    set j := firstAbove M t k ω with hj
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have h2 : max (M (t j) ω - k j) 0 - ∑ l, (if l < j then
        (if k l < M (t l) ω then max (M (t j) ω - k j) 0 else 0) else 0) ≤
        max (M (t j) ω - k j) 0 := sub_le_self _ (Finset.sum_nonneg fun l _ => hterm j l)
    have h3 : ∑ i ∈ Finset.univ.erase j, (max (M (t i) ω - k i) 0 - ∑ l, if l < i then
        (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | hgt
      · have h4 : ¬ k i < M (t i) ω := by
          rw [hf] at hlt; exact Fin.find_min h hlt
        rw [max_eq_right (by linarith)]
        exact sub_nonpos.2 (Finset.sum_nonneg fun l _ => by split_ifs <;> exact le_rfl)
      · refine sub_nonpos.2 (le_trans ?_ (Finset.single_le_sum (fun l _ => hterm i l)
          (Finset.mem_univ j)))
        rw [ite_eq_left hgt, ite_eq_left h1]
    linarith
  · refine le_trans (Finset.sum_nonpos fun i _ => ?_) (le_max_right _ _)
    have h4 : ¬ k i < M (t i) ω := fun hi => h ⟨i, hi⟩
    rw [max_eq_right (by linarith)]
    exact sub_nonpos.2 (Finset.sum_nonneg fun l _ => by split_ifs <;> exact le_rfl)

/-- The overlap terms are of smaller order than the common price `exp (-G ^ 2 / 2)`. -/
theorem overlap_small {q D ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hε : 0 < ε) :
    ∀ᶠ G : ℝ in atTop,
      Real.exp (-G ^ 2 / (1 + q) + D * G) ≤ ε * Real.exp (-G ^ 2 / 2) := by
  set e := 1 / (1 + q) - 1 / 2 with he
  have he0 : 0 < e := by
    rw [he, sub_pos]; exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop ((|D| + |Real.log ε|) / e), eventually_ge_atTop (1 : ℝ)]
    with G hG hG1
  nth_rewrite 1 [← Real.exp_log hε]
  rw [← Real.exp_add, Real.exp_le_exp]
  rw [div_le_iff₀ he0] at hG
  have h1 : -G ^ 2 / (1 + q) = -(e * G) * G - G ^ 2 / 2 := by rw [he]; ring
  have h2 : (|D| + |Real.log ε|) * G ≤ G * e * G :=
    mul_le_mul_of_nonneg_right hG (by linarith)
  have h3 : D * G ≤ |D| * G := mul_le_mul_of_nonneg_right (le_abs_self D) (by linarith)
  have h4 : |Real.log ε| ≤ |Real.log ε| * G := le_mul_of_one_le_right (abs_nonneg _) hG1
  have h5 := neg_abs_le (Real.log ε)
  rw [h1]; nlinarith

/-- **Deep strikes.** The Black-Scholes American price can be close to `n + 1` times the common European
price, whatever the probability space and the Brownian motion on it. -/
theorem exists_deep_strikes {σ : ℝ} (hσ : 0 < σ) {n : ℕ} {T : ℝ≥0} {t : Fin (n + 1) → Set.Iic T}
    (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : Fin (n + 1) → ℝ) (c : ℝ), IsAdmissible k ∧ 0 < c ∧ (∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) ∧
      ∀ (Ω : Type v) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
        (hW : ∀ s, StronglyMeasurable (W s)), IsPreBrownianReal W P →
        ((n : ℝ) + 1 - ε) * c ≤ blackScholesRule σ t P W hW k := by
  classical
  have htp : ∀ i, 0 < (t i : ℝ≥0) := fun i => ht0.trans_le (ht.monotone (Fin.zero_le i))
  have hlt : ∀ {l i}, l < i → (t l : ℝ≥0) < t i := fun h => ht h
  choose A hA0 hA using fun i => strike_log_near hσ (htp i)
  set B := ∑ i, A i with hB
  have hAB : ∀ i, A i ≤ B := fun i => Finset.single_le_sum (fun j _ => hA0 j) (Finset.mem_univ i)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun j _ => hA0 j
  set ε' := ε / ((n + 1 : ℝ) * (n + 1)) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hsmall : ∀ᶠ G : ℝ in atTop, ∀ i l : Fin (n + 1), l < i →
      Real.exp (-G ^ 2 / (1 + √((t l : ℝ≥0) : ℝ) / √((t i : ℝ≥0) : ℝ)) +
        2 * (σ * √((t i : ℝ≥0) : ℝ) + B) * G) ≤ ε' * Real.exp (-G ^ 2 / 2) := by
    refine eventually_all.2 fun i => eventually_all.2 fun l => ?_
    by_cases hli : l < i
    · refine (overlap_small (by positivity) ?_ hε'0).mono fun G hG _ => hG
      rw [div_lt_one (Real.sqrt_pos.2 (NNReal.coe_pos.2 (htp i)))]
      exact Real.sqrt_lt_sqrt (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.2 (hlt hli))
    · exact Eventually.of_forall fun G h => (hli h).elim
  have hlim : Tendsto (fun G : ℝ => Real.exp (-G ^ 2 / 2)) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun G : ℝ => G ^ 2 / 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
    exact (tendsto_neg_atTop_atBot.comp this).congr fun G => by simp [neg_div]
  have hdeep : ∀ᶠ G : ℝ in atTop, ∀ i, Real.exp (-G ^ 2 / 2) < bsCall σ (t i : ℝ≥0) 1 :=
    eventually_all.2 fun i => hlim.eventually (gt_mem_nhds (bsCall_pos hσ (htp i) 1))
  obtain ⟨G, h1, h2, hG⟩ := (hsmall.and (hdeep.and (eventually_gt_atTop 0))).exists
  set c := Real.exp (-G ^ 2 / 2) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := by
    rw [hc, Real.exp_lt_one_iff]; have := pow_pos hG 2; linarith
  obtain ⟨K, y, Θ, hK⟩ := exists_strikeCurve hc0 hc1
  set k : Fin (n + 1) → ℝ := fun i => K (σ ^ 2 * (t i : ℝ≥0)) with hk
  have hprice : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c := fun i => hK.price σ _ hσ (htp i)
  have hk1 : ∀ i, 1 ≤ k i := fun i => by
    by_contra hcon
    have := bsCall_antitone σ (t i : ℝ≥0) (not_le.1 hcon).le
    rw [hprice i] at this
    exact absurd (h2 i) (not_lt.2 this)
  have hadm : IsAdmissible k :=
    ⟨zero_lt_one.trans_le (hk1 0), fun l i hli => hK.strictMono_time hσ (htp l) (hlt hli)⟩
  -- normalised log strikes
  have hS : ∀ i, 0 < σ * √((t i : ℝ≥0) : ℝ) := fun i =>
    mul_pos hσ (Real.sqrt_pos.2 (NNReal.coe_pos.2 (htp i)))
  set x : Fin (n + 1) → ℝ := fun i => Real.log (k i) / (σ * √((t i : ℝ≥0) : ℝ)) with hx
  have hxk : ∀ i, Real.exp (x i * (σ * √((t i : ℝ≥0) : ℝ))) = k i := fun i => by
    rw [hx, div_mul_cancel₀ _ (hS i).ne', Real.exp_log (by linarith [hk1 i])]
  have hxG : ∀ i, |x i - G| ≤ B := fun i =>
    (hA i (x i) G (div_nonneg (Real.log_nonneg (hk1 i)) (hS i).le) hG.le
      (by rw [hxk, hprice])).trans (hAB i)
  refine ⟨k, c, hadm, hc0, hprice, fun Ω m P W hW hBM => ?_⟩
  have : IsProbabilityMeasure P := hBM.isGaussianProcess.isProbabilityMeasure
  set M := blackScholesPrice σ W T with hM
  have hlaw : ∀ i, HasLaw (M (t i)) (bsLaw σ (t i : ℝ≥0)) P := fun i =>
    hasLaw_blackScholesPrice hBM σ T (t i)
  have hmart := martingale_blackScholesPrice hW hBM σ T
  have hint : ∀ i, Integrable (fun ω => max (M (t i) ω - k i) 0) P := fun i =>
    (integral_payoff hlaw k i).1
  have hMm : ∀ i, StronglyMeasurable (M (t i)) := fun i =>
    (hmart.1 (t i)).mono ((brownianFiltration W hW T).le _)
  have hoint : ∀ i l, Integrable (fun ω => if l < i then
      (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) P := fun i l => by
    by_cases hli : l < i
    · simp only [hli, ite_true]
      exact (hint i).indicator (measurableSet_lt measurable_const (hMm l).measurable)
    · simp only [hli, ite_false]; exact integrable_zero _ _ _
  have hover : ∀ i l, ∫ ω, (if l < i then
      (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) ∂P ≤ ε' * c := by
    intro i l
    by_cases hli : l < i
    · simp only [hli, ite_true]
      refine le_trans (le_of_eq ?_) ((overlap_le hBM hσ (htp l) (hlt hli) hB0 hG.le
        (hxG l) (hxG i)).trans (h1 i l hli))
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [hxk, hM, blackScholesPrice]
    · simp only [hli, ite_false, integral_zero]; positivity
  set f : Ω → ℝ := fun ω => ∑ i, (max (M (t i) ω - k i) 0 - ∑ l, if l < i then
      (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) with hf
  have hfint : ∀ i ∈ Finset.univ, Integrable (fun ω => max (M (t i) ω - k i) 0 - ∑ l, if l < i then
      (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) P := fun i _ =>
    (hint i).sub (integrable_finsetSum _ fun l _ => hoint i l)
  have hf1 : ((n : ℝ) + 1 - ε) * c ≤ ∫ ω, f ω ∂P := by
    rw [hf, integral_finsetSum _ hfint]
    have h3 : ∀ i ∈ Finset.univ, c - (n + 1) * (ε' * c) ≤ ∫ ω, (max (M (t i) ω - k i) 0 -
        ∑ l, if l < i then (if k l < M (t l) ω then max (M (t i) ω - k i) 0 else 0) else 0) ∂P := by
      intro i _
      rw [integral_sub (hint i) (integrable_finsetSum _ fun l _ => hoint i l),
        integral_finsetSum _ fun l _ => hoint i l, (integral_payoff hlaw k i).2, hprice i]
      have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hover i l
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one] at this
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, hε']
    field_simp
  have hν := isExerciseRule_firstAbove _ M hmart.1 t ht k
  refine hf1.trans (le_trans ?_ (le_csSup (bddAbove_exerciseValue hlaw k) ⟨_, hν, rfl⟩))
  refine integral_mono (integrable_finsetSum _ hfint) ?_ fun ω => payoff_firstAbove_ge M t k ω
  have hνm : ∀ i, MeasurableSet {ω | firstAbove M t k ω = i} := fun i => by
    have h5 := (hν.measurableSet_eq (t i))
    have h7 : {ω | firstAbove M t k ω = i} = {ω | ((t (firstAbove M t k ω) : Set.Iic T) :
        WithTop (Set.Iic T)) = t i} := by
      ext ω
      exact ⟨fun h => congrArg (fun j => ((t j : Set.Iic T) : WithTop (Set.Iic T))) h,
        fun h => ht.injective (WithTop.coe_injective h)⟩
    rw [h7]
    exact (brownianFiltration W hW T).le (t i) _ h5
  have h6 : (fun ω => max (M (t (firstAbove M t k ω)) ω - k (firstAbove M t k ω)) 0) =
      fun ω => ∑ i, {ω | firstAbove M t k ω = i}.indicator
        (fun ω => max (M (t i) ω - k i) 0) ω := by
    funext ω
    rw [Finset.sum_eq_single (firstAbove M t k ω)]
    · simp
    · exact fun i _ hi => Set.indicator_of_notMem (fun h => hi h.symm) _
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [h6]
  exact integrable_finsetSum _ fun i _ => (hint i).indicator (hνm i)

end

end AmericanCallFullSurfaceMinimaxFactor
