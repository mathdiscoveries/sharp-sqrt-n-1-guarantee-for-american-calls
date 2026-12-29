/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Limits of path laws

A sequence of laws on the space of paths over the dyadic times is tight when the fourth moments at
each time are bounded. By Prokhorov's theorem it then has a cluster point. `exists_limit_law` shows
what a cluster point keeps: limits of the marginal laws, the martingale property, the bound for
randomised exercise at finitely many times, and bounds for the fourth moments of the increments. The
last three involve unbounded functions or weights that need not be continuous. So the file first
proves that weak limits commute with integrals of continuous functions whose squares have bounded
means, and that weights adapted to the path are almost sure limits of continuous adapted weights.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

section Weak

variable {E ι : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {F : Filter ι}
  [NeBot F] {μ : ι → Measure E} [∀ j, IsProbabilityMeasure (μ j)] {ν : Measure E}
  [IsProbabilityMeasure ν]

/-- Fatou's lemma for weak limits. It carries the moment bounds over to the limit law. -/
theorem weakLimit_integral_le
    (h : ∀ f : E →ᵇ ℝ, Tendsto (fun j => ∫ x, f x ∂μ j) F (𝓝 (∫ x, f x ∂ν)))
    {G : E → ℝ} (hG : Continuous G) (hG0 : ∀ x, 0 ≤ G x) (hi : ∀ j, Integrable G (μ j))
    {B : ι → ℝ} {B' : ℝ} (hB : Tendsto B F (𝓝 B')) (hGB : ∀ j, ∫ x, G x ∂μ j ≤ B j) :
    Integrable G ν ∧ ∫ x, G x ∂ν ≤ B' := by
  let f : ℕ → E →ᵇ ℝ := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (G x) n) (hG.min continuous_const) n fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hG0 x) n.cast_nonneg)]; exact min_le_right _ _
  have hf : ∀ n x, f n x = min (G x) n := fun _ _ => rfl
  have h1 : ∀ n, ∫ x, f n x ∂ν ≤ B' := fun n =>
    le_of_tendsto_of_tendsto' (h (f n)) hB fun j =>
      (integral_mono ((f n).integrable _) (hi j) fun x => min_le_left _ _).trans (hGB j)
  have hB0 : 0 ≤ B' := (integral_nonneg fun x => le_min (hG0 x) (Nat.cast_nonneg 0)).trans (h1 0)
  have h2 : ∫⁻ x, ENNReal.ofReal (G x) ∂ν ≤ ENNReal.ofReal B' := by
    have hmono : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f n x) ∂ν) atTop
        (𝓝 (∫⁻ x, ENNReal.ofReal (G x) ∂ν)) := by
      refine lintegral_tendsto_of_tendsto_of_monotone
        (fun n => ((f n).continuous.measurable.ennreal_ofReal).aemeasurable)
        (ae_of_all _ fun x a b hab => ENNReal.ofReal_le_ofReal
          (min_le_min le_rfl (Nat.cast_le.2 hab))) (ae_of_all _ fun x => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈G x⌉₊] with n hn
      rw [hf, min_eq_left (Nat.ceil_le.1 hn)]
    refine le_of_tendsto' hmono fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable _)
      (ae_of_all _ fun x => le_min (hG0 x) n.cast_nonneg)]
    exact ENNReal.ofReal_le_ofReal (h1 n)
  have h3 : Integrable G ν := by
    refine ⟨hG.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hG0)]
    exact h2.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h3, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h3 (ae_of_all _ hG0)] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hB0).1 h2

/-- Weak limits commute with the integral of an unbounded continuous function whose square has
bounded means. The payoffs and the price increments are such functions. -/
theorem weakLimit_tendsto_integral
    (h : ∀ f : E →ᵇ ℝ, Tendsto (fun j => ∫ x, f x ∂μ j) F (𝓝 (∫ x, f x ∂ν)))
    {G f : E → ℝ} (hG : Continuous G) (hf : Continuous f) (hfG : ∀ x, f x ^ 2 ≤ G x)
    (hi : ∀ j, Integrable G (μ j)) {B : ℝ} (hB : ∀ j, ∫ x, G x ∂μ j ≤ B) :
    Integrable f ν ∧ Tendsto (fun j => ∫ x, f x ∂μ j) F (𝓝 (∫ x, f x ∂ν)) := by
  have hG0 : ∀ x, 0 ≤ G x := fun x => (sq_nonneg _).trans (hfG x)
  obtain ⟨hGν, hBν⟩ := weakLimit_integral_le h hG hG0 hi tendsto_const_nhds hB
  have hfi : ∀ (m : Measure E) [IsProbabilityMeasure m], Integrable G m → Integrable f m :=
    fun m _ hm => ((integrable_const (1 : ℝ)).add hm).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by
        have := hfG x
        rw [Real.norm_eq_abs, Pi.add_apply]
        nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1), abs_nonneg (f x)])
  refine ⟨hfi ν hGν, ?_⟩
  let g : ℕ → E →ᵇ ℝ := fun n => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => max (-(n : ℝ)) (min (f x) n)) (by fun_prop) n fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
        (min_le_right _ _)⟩
  have hB0 : 0 ≤ B := (integral_nonneg hG0).trans hBν
  have key : ∀ (m : Measure E) [IsProbabilityMeasure m], Integrable G m → ∫ x, G x ∂m ≤ B →
      ∀ n : ℕ, 0 < n → |∫ x, f x ∂m - ∫ x, g n x ∂m| ≤ B / n := by
    intro m _ hm hmB n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    rw [← integral_sub (hfi m hm) ((g n).integrable _), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hm.div_const n) (ae_of_all _ fun x => ?_)).trans ?_
    · change |f x - max (-(n : ℝ)) (min (f x) n)| ≤ G x / n
      rw [le_div_iff₀ hn']
      refine le_trans ?_ (hfG x)
      rcases le_total (f x) n with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (-(n : ℝ)) (f x) with h2 | h2
        · rw [max_eq_right h2]; simp [sq_nonneg]
        · rw [max_eq_left h2, abs_of_nonpos (by linarith)]; nlinarith
      · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; nlinarith
    · rw [integral_div]; gcongr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * B / ε)
  have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hBn : B / (n + 1 : ℕ) < ε / 3 := by
    rw [div_lt_iff₀ hn1]; rw [div_lt_iff₀ hε] at hn; push_cast; nlinarith
  filter_upwards [(Metric.tendsto_nhds.1 (h (g (n + 1)))) (ε / 3) (by positivity)] with j hj
  rw [Real.dist_eq] at hj ⊢
  have a1 := key (μ j) (hi j) (hB j) (n + 1) n.succ_pos
  have a2 := key ν hGν hBν (n + 1) n.succ_pos
  rw [abs_le] at a1 a2
  rw [abs_lt] at hj ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, hj.1, hj.2]

end Weak

/-- Laws of paths with bounded fourth moments at each time are tight. -/
theorem pathLaws_tight (Q : ℕ → ProbabilityMeasure (Dyadic₀ → ℝ))
    (hmom : ∀ d : Dyadic₀, ∃ B : ℝ, ∀ j,
      Integrable (fun x : Dyadic₀ → ℝ => x d ^ 4) (Q j : Measure (Dyadic₀ → ℝ)) ∧
        ∫ x, x d ^ 4 ∂(Q j : Measure (Dyadic₀ → ℝ)) ≤ B) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (Dyadic₀ → ℝ)) : Measure (Dyadic₀ → ℝ)) |
      μ ∈ Set.range Q} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨e, he0, he⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' Dyadic₀
  choose B hB using hmom
  have hr : ∀ d, ∃ r : ℝ, 0 < r ∧ B d / r ^ 4 ≤ e d := fun d => by
    have h1 : Tendsto (fun r : ℝ => B d / r ^ 4) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    obtain ⟨r, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (NNReal.coe_pos.2 (he0 d)))).and
      (eventually_gt_atTop 0)).exists
    exact ⟨r, h3, h2.le⟩
  choose r hr0 hr using hr
  refine ⟨Set.pi Set.univ fun d => Set.Icc (-(r d)) (r d),
    isCompact_univ_pi fun d => isCompact_Icc, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  have hsub : (Set.pi Set.univ fun d => Set.Icc (-(r d)) (r d))ᶜ ⊆
      ⋃ d, {x : Dyadic₀ → ℝ | r d ^ 4 ≤ x d ^ 4} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨d, hd⟩ := hx
    refine Set.mem_iUnion.2 ⟨d, ?_⟩
    have : r d ≤ |x d| := by
      by_contra! hc
      exact hd ⟨(abs_lt.1 hc).1.le, (abs_lt.1 hc).2.le⟩
    change r d ^ 4 ≤ x d ^ 4
    calc r d ^ 4 ≤ |x d| ^ 4 := pow_le_pow_left₀ (hr0 d).le this 4
      _ = x d ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans (le_trans ?_ he.le))
  refine ENNReal.tsum_le_tsum fun d => ?_
  have h4 : 0 < r d ^ 4 := pow_pos (hr0 d) 4
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := (Q j : Measure (Dyadic₀ → ℝ)))
    (ae_of_all _ fun x : Dyadic₀ → ℝ => (by positivity : 0 ≤ x d ^ 4)) (hB d j).1 (r d ^ 4)
  rw [← ofReal_measureReal (by finiteness)]
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_coe_nnreal).le
  refine le_trans ?_ (hr d)
  rw [le_div_iff₀ h4, mul_comm]
  exact hm.trans (hB d j).2

/-- A `[0, 1]`-valued weight that depends on the path up to time `d` is the almost sure limit of
continuous ones. Weak limits need continuous weights. -/
theorem exists_continuous_weights (Q : Measure (Dyadic₀ → ℝ)) [IsProbabilityMeasure Q] (d : Dyadic₀)
    {ξ : (Dyadic₀ → ℝ) → ℝ} (hξ : Measurable[pathAlg d] ξ) (h01 : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) :
    ∃ g : ℕ → (Dyadic₀ → ℝ) → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n, Measurable[pathAlg d] (g n)) ∧
      (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) ∧ ∀ᵐ x ∂Q, Tendsto (fun n => g n x) atTop (𝓝 (ξ x)) := by
  let π : (Dyadic₀ → ℝ) → ({e : Dyadic₀ // e ≤ d} → ℝ) := fun x e => x e.1
  have hπc : Continuous π := by fun_prop
  have hπ : pathAlg d = MeasurableSpace.comap π inferInstance := by
    simp only [pathAlg, MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      iSup_subtype]
    rfl
  have hπm : Measurable[pathAlg d] π := by rw [hπ]; exact comap_measurable π
  rw [hπ] at hξ
  obtain ⟨h, hhm, rfl⟩ := hξ.exists_eq_measurable_comp
  have : IsProbabilityMeasure (Q.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπc.measurable.aemeasurable).2 inferInstance
  let h' : ({e : Dyadic₀ // e ≤ d} → ℝ) → ℝ := fun z => max 0 (min (h z) 1)
  have hh' : ∀ x, h' (π x) = h (π x) := fun x => by
    have := h01 x
    simp only [Function.comp] at this
    simp only [h']; rw [min_eq_left this.2, max_eq_right this.1]
  have hh'm : Measurable h' := by fun_prop
  have hint : Integrable h' (Q.map π) :=
    Integrable.of_bound hh'm.aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_right _ _))
  have hex : ∀ n : ℕ, ∃ g : ({e : Dyadic₀ // e ≤ d} → ℝ) →ᵇ ℝ,
      eLpNorm (h' - (g : _ → ℝ)) 1 (Q.map π) ≤ (n : ℝ≥0∞)⁻¹ := fun n => by
    obtain ⟨g, hg, -⟩ := (memLp_one_iff_integrable.2 hint).exists_boundedContinuous_eLpNorm_sub_le
      ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n))
    exact ⟨g, hg⟩
  choose g hg using hex
  have hlim : TendstoInMeasure (Q.map π) (fun n => (g n : _ → ℝ)) atTop h' := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (Eventually.of_forall fun n => zero_le)
      (Eventually.of_forall fun n => ?_)
    rw [← eLpNorm_neg, neg_sub]; exact hg n
  obtain ⟨ns, -, hns⟩ := hlim.exists_seq_tendsto_ae
  have hns' := ae_of_ae_map hπc.measurable.aemeasurable hns
  refine ⟨fun n x => max 0 (min (g (ns n) (π x)) 1), fun n => ?_, fun n => ?_, fun n x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, ?_⟩
  · exact continuous_const.max (((g (ns n)).continuous.comp hπc).min continuous_const)
  · exact (measurable_const.max ((g (ns n)).continuous.measurable.min measurable_const)).comp hπm
  · filter_upwards [hns'] with x hx
    have h2 : Tendsto (fun n => max 0 (min (g (ns n) (π x)) 1)) atTop
        (𝓝 (max 0 (min (h' (π x)) 1))) :=
      tendsto_const_nhds.max (hx.min tendsto_const_nhds)
    have h3 := h01 x
    simp only [Function.comp] at h3 ⊢
    rwa [hh', min_eq_left h3.2, max_eq_right h3.1] at h2

/-- The unnormalised continuous weights are cut off so that their sum stays at most one. -/
theorem exists_continuous_exercise (Q : Measure (Dyadic₀ → ℝ)) [IsProbabilityMeasure Q] {M : ℕ}
    {s : Fin M → Dyadic₀} (hs : Monotone s) {ρ : Fin M → (Dyadic₀ → ℝ) → ℝ}
    (hρ : ∀ i, Measurable[pathAlg (s i)] (ρ i)) (h0 : ∀ i x, 0 ≤ ρ i x) (h1 : ∀ x, ∑ i, ρ i x ≤ 1) :
    ∃ r : ℕ → Fin M → (Dyadic₀ → ℝ) → ℝ, (∀ n i, Continuous (r n i)) ∧
      (∀ n i, Measurable[pathAlg (s i)] (r n i)) ∧ (∀ n i x, 0 ≤ r n i x) ∧
      (∀ n x, ∑ i, r n i x ≤ 1) ∧
      ∀ᵐ x ∂Q, ∀ i, Tendsto (fun n => r n i x) atTop (𝓝 (ρ i x)) := by
  have h01 : ∀ i x, 0 ≤ ρ i x ∧ ρ i x ≤ 1 := fun i x =>
    ⟨h0 i x, (Finset.single_le_sum (fun j _ => h0 j x) (Finset.mem_univ i)).trans (h1 x)⟩
  choose g hgc hgm hg01 hgl using fun i => exists_continuous_weights Q (s i) (hρ i) (h01 i)
  let S : ℕ → ℕ → (Dyadic₀ → ℝ) → ℝ := fun n m x =>
    min 1 (∑ j : Fin M, if j.val < m then g j n x else 0)
  have hSm : ∀ n x, Monotone fun m => S n m x := fun n x m m' hmm => by
    refine min_le_min le_rfl (Finset.sum_le_sum fun j _ => ?_)
    split_ifs with a b b
    · exact le_rfl
    · omega
    · exact (hg01 j n x).1
    · exact le_rfl
  have hSc : ∀ n m, Continuous (S n m) := fun n m => by
    refine continuous_const.min (continuous_finsetSum _ fun j _ => ?_)
    split_ifs
    · exact hgc j n
    · exact continuous_const
  have hSa : ∀ n (i : Fin M) m, m ≤ i.val + 1 → Measurable[pathAlg (s i)] (S n m) :=
    fun n i m hm => by
      refine measurable_const.min (Finset.measurable_fun_sum _ fun j _ => ?_)
      split_ifs with a
      · have hji : j ≤ i := Fin.le_def.2 (by omega)
        exact (hgm j n).mono (biSup_mono fun e he => he.trans (hs hji)) le_rfl
      · exact measurable_const
  refine ⟨fun n i x => S n (i + 1) x - S n i x, fun n i => (hSc _ _).sub (hSc _ _),
    fun n i => (hSa n i _ le_rfl).sub (hSa n i _ (Nat.le_succ _)),
    fun n i x => sub_nonneg.2 (hSm n x (Nat.le_succ _)), fun n x => ?_, ?_⟩
  · rw [Fin.sum_univ_eq_sum_range (fun m => S n (m + 1) x - S n m x) M,
      Finset.sum_range_sub fun m => S n m x]
    have a1 : S n M x ≤ 1 := min_le_left _ _
    have a2 : 0 ≤ S n 0 x := le_min zero_le_one (by simp)
    linarith
  · filter_upwards [ae_all_iff.2 hgl] with x hx i
    have hS : ∀ m, Tendsto (fun n => S n m x) atTop
        (𝓝 (∑ j : Fin M, if j.val < m then ρ j x else 0)) := fun m => by
      have hle : (∑ j : Fin M, if j.val < m then ρ j x else 0) ≤ 1 := by
        refine (Finset.sum_le_sum fun j _ => ?_).trans (h1 x)
        split_ifs
        · exact le_rfl
        · exact h0 j x
      have : Tendsto (fun n => S n m x) atTop
          (𝓝 (min 1 (∑ j : Fin M, if j.val < m then ρ j x else 0))) := by
        refine tendsto_const_nhds.min (tendsto_finsetSum _ fun j _ => ?_)
        split_ifs
        · exact hx j
        · exact tendsto_const_nhds
      rwa [min_eq_right hle] at this
    have h2 := (hS (i + 1)).sub (hS i)
    convert h2 using 2
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      have : j.val ≠ i.val := fun h => hj (Fin.ext h)
      by_cases a : j.val < i.val
      · simp [a, Nat.lt_succ_of_lt a]
      · rw [ite_eq_right_iff.2 fun b => by omega, ite_eq_right_iff.2 fun b => by omega, sub_zero]
    · simp

/-- **Limits of path laws.** If the marginal laws converge to the Black-Scholes laws and the fourth
moments at each time are bounded, some cluster point of the laws has the Black-Scholes marginals. It
keeps the martingale property, the bounds for exercise and the bounds for the fourth moments of the
increments. -/
theorem exists_limit_law {σ : ℝ} {κ : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (Q : ℕ → ProbabilityMeasure (Dyadic₀ → ℝ))
    (hlaw : ∀ (d : Dyadic₀) (f : BoundedContinuousFunction ℝ ℝ),
      Tendsto (fun j => ∫ x, f (x d) ∂(Q j : Measure (Dyadic₀ → ℝ))) atTop
        (𝓝 (∫ y, f y ∂bsLaw σ d.1)))
    (hmom : ∀ d : Dyadic₀, ∃ B : ℝ, ∀ j,
      Integrable (fun x : Dyadic₀ → ℝ => x d ^ 4) (Q j : Measure (Dyadic₀ → ℝ)) ∧
        ∫ x, x d ^ 4 ∂(Q j : Measure (Dyadic₀ → ℝ)) ≤ B)
    (hmart : ∀ j, IsMartingaleLaw (Q j : Measure (Dyadic₀ → ℝ)))
    (C : ℕ → ℝ) (C' : ℝ) (hC : Tendsto C atTop (𝓝 C'))
    (hstar : ∀ j, IsExerciseBound κ a b (C j) (Q j : Measure (Dyadic₀ → ℝ))) :
    ∃ Q' : ProbabilityMeasure (Dyadic₀ → ℝ),
      (∀ d : Dyadic₀, (Q' : Measure (Dyadic₀ → ℝ)).map (fun x => x d) = bsLaw σ d.1) ∧
      IsMartingaleLaw (Q' : Measure (Dyadic₀ → ℝ)) ∧
      IsExerciseBound κ a b C' (Q' : Measure (Dyadic₀ → ℝ)) ∧
      ∀ (d e : Dyadic₀) (B : ℕ → ℝ) (B' : ℝ), Tendsto B atTop (𝓝 B') →
        (∀ j, ∫ x, (x d - x e) ^ 4 ∂(Q j : Measure (Dyadic₀ → ℝ)) ≤ B j) →
        ∫ x, (x d - x e) ^ 4 ∂(Q' : Measure (Dyadic₀ → ℝ)) ≤ B' := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Q', -, hQ'⟩ := (isCompact_closure_of_isTightMeasureSet
    (pathLaws_tight Q hmom)).ultrafilter_le_nhds (U.map Q)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun j => subset_closure ⟨j, rfl⟩)))
  have hw : ∀ f : (Dyadic₀ → ℝ) →ᵇ ℝ, Tendsto (fun j => ∫ x, f x ∂(Q j : Measure (Dyadic₀ → ℝ))) U
      (𝓝 (∫ x, f x ∂(Q' : Measure (Dyadic₀ → ℝ)))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ'
  choose B hB using hmom
  -- the increments and the payoffs, against continuous weights
  have hinc : ∀ (d e : Dyadic₀) (r : (Dyadic₀ → ℝ) → ℝ), Continuous r → (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      Tendsto (fun j => ∫ x, (x e - x d) * r x ∂(Q j : Measure (Dyadic₀ → ℝ))) U
        (𝓝 (∫ x, (x e - x d) * r x ∂(Q' : Measure (Dyadic₀ → ℝ)))) := by
    intro d e r hr hr1
    refine (weakLimit_tendsto_integral (G := fun x => (x e ^ 4 + x d ^ 4) + 2) hw (by fun_prop)
      (by fun_prop) (fun x => ?_) (fun j => ((hB e j).1.add (hB d j).1).add (integrable_const _))
      (B := B e + B d + 2) fun j => ?_).2
    · have hr2 : r x ^ 2 ≤ 1 := pow_le_one₀ (hr1 x).1 (hr1 x).2
      have := mul_le_mul_of_nonneg_left hr2 (sq_nonneg (x e - x d))
      nlinarith [sq_nonneg (x e + x d), sq_nonneg (x e ^ 2 - 1), sq_nonneg (x d ^ 2 - 1)]
    · have h1 : Integrable (fun x : Dyadic₀ → ℝ => x e ^ 4 + x d ^ 4) (Q j : Measure _) :=
        (hB e j).1.add (hB d j).1
      rw [integral_add h1 (integrable_const _), integral_add (hB e j).1 (hB d j).1]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith [(hB e j).2, (hB d j).2]
  have hpay : ∀ (d : Dyadic₀) (z : ℝ) (r : (Dyadic₀ → ℝ) → ℝ), Continuous r →
      (∀ x, 0 ≤ r x ∧ r x ≤ 1) →
      Tendsto (fun j => ∫ x, max (x d - z) 0 * r x ∂(Q j : Measure (Dyadic₀ → ℝ))) U
        (𝓝 (∫ x, max (x d - z) 0 * r x ∂(Q' : Measure (Dyadic₀ → ℝ)))) := by
    intro d z r hr hr1
    refine (weakLimit_tendsto_integral (G := fun x => x d ^ 4 + (1 + 2 * z ^ 2)) hw (by fun_prop)
      (by fun_prop) (fun x => ?_) (fun j => (hB d j).1.add (integrable_const _))
      (B := B d + (1 + 2 * z ^ 2)) fun j => ?_).2
    · have hr2 : r x ^ 2 ≤ 1 := pow_le_one₀ (hr1 x).1 (hr1 x).2
      have := mul_le_mul_of_nonneg_left hr2 (sq_nonneg (max (x d - z) 0))
      have h3 : max (x d - z) 0 ^ 2 ≤ (x d - z) ^ 2 := by
        rcases max_cases (x d - z) 0 with h | h <;> rw [h.1]
        nlinarith [sq_nonneg (x d - z)]
      nlinarith [sq_nonneg (x d + z), sq_nonneg (x d ^ 2 - 1)]
    · rw [integral_add (hB d j).1 (integrable_const _)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      linarith [(hB d j).2]
  have hint : ∀ d, Integrable (fun x : Dyadic₀ → ℝ => x d) (Q' : Measure (Dyadic₀ → ℝ)) := fun d =>
    (weakLimit_tendsto_integral (G := fun x => x d ^ 4 + 1) hw (by fun_prop) (by fun_prop)
      (fun x => by nlinarith [sq_nonneg (x d ^ 2 - 1)])
      (fun j => (hB d j).1.add (integrable_const _)) (B := B d + 1) fun j => by
        rw [integral_add (hB d j).1 (integrable_const _)]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        linarith [(hB d j).2]).1
  -- almost sure limits of weights, against an integrable function
  have hdom : ∀ (f : (Dyadic₀ → ℝ) → ℝ), Integrable f (Q' : Measure (Dyadic₀ → ℝ)) →
      ∀ (g : ℕ → (Dyadic₀ → ℝ) → ℝ) (r : (Dyadic₀ → ℝ) → ℝ), (∀ n, Continuous (g n)) →
      (∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) →
      (∀ᵐ x ∂(Q' : Measure (Dyadic₀ → ℝ)), Tendsto (fun n => g n x) atTop (𝓝 (r x))) →
      Tendsto (fun n => ∫ x, f x * g n x ∂(Q' : Measure (Dyadic₀ → ℝ))) atTop
        (𝓝 (∫ x, f x * r x ∂(Q' : Measure (Dyadic₀ → ℝ)))) := by
    intro f hf g r hg hg1 hgr
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => hf.aestronglyMeasurable.mul (hg n).aestronglyMeasurable) hf.norm
      (fun n => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs (g n x), abs_of_nonneg (hg1 n x).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hg1 n x).2
    · filter_upwards [hgr] with x hx
      exact tendsto_const_nhds.mul hx
  refine ⟨Q', fun d => ?_, ⟨hint, fun d e hde ξ hξ hξ1 => ?_⟩, ?_, ?_⟩
  · have : IsProbabilityMeasure ((Q' : Measure (Dyadic₀ → ℝ)).map (fun x => x d)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply d).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (bsLaw σ d.1) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (measurable_pi_apply d).aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (hw (f.compContinuous ⟨fun x => x d, continuous_apply d⟩))
      ((hlaw d f).mono_left hU)
  · obtain ⟨g, hgc, hgm, hg1, hgl⟩ := exists_continuous_weights
      (Q' : Measure (Dyadic₀ → ℝ)) d hξ hξ1
    have h0 : ∀ n, ∫ x, (x e - x d) * g n x ∂(Q' : Measure (Dyadic₀ → ℝ)) = 0 := fun n =>
      tendsto_nhds_unique (hinc d e (g n) (hgc n) (hg1 n)) (by
        simp_rw [fun j => (hmart j).2 d e hde (g n) (hgm n) (hg1 n)]; exact tendsto_const_nhds)
    have := hdom (fun x => x e - x d) ((hint e).sub (hint d)) g ξ hgc hg1 hgl
    simp_rw [h0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · intro M s ρ hs hsab hρ hρ0 hρ1
    obtain ⟨r, hrc, hrm, hr0, hr1, hrl⟩ := exists_continuous_exercise
      (Q' : Measure (Dyadic₀ → ℝ)) hs hρ hρ0 hρ1
    have hr01 : ∀ n i x, 0 ≤ r n i x ∧ r n i x ≤ 1 := fun n i x =>
      ⟨hr0 n i x, (Finset.single_le_sum (fun j _ => hr0 n j x) (Finset.mem_univ i)).trans (hr1 n x)⟩
    refine le_of_tendsto' (tendsto_finsetSum _ fun i _ =>
      hdom (fun x => max (x (s i) - κ (s i).1) 0) (((hint _).sub (integrable_const _)).pos_part)
        (fun n => r n i) (ρ i) (fun n => hrc n i) (fun n => hr01 n i)
        (hrl.mono fun x hx => hx i)) fun n => ?_
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun i _ =>
      hpay (s i) (κ (s i).1) (r n i) (hrc n i) (hr01 n i)) (hC.mono_left hU) fun j =>
        hstar j M s (r n) hs hsab (hrm n) (hr0 n) (hr1 n)
  · intro d e D D' hD hDB
    refine (weakLimit_integral_le (G := fun x => (x d - x e) ^ 4) hw (by fun_prop)
      (fun x => by positivity) (fun j => ?_) (hD.mono_left hU) hDB).2
    refine (((hB d j).1.add (hB e j).1).const_mul 8).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (x d ^ 2 - x e ^ 2), sq_nonneg ((x d + x e) ^ 2), sq_nonneg (x d - x e),
      sq_nonneg (x d + x e), mul_nonneg (sq_nonneg (x d - x e)) (sq_nonneg (x d + x e)),
      sq_nonneg (x d * x e), sq_nonneg (x d ^ 2 + x e ^ 2 + 2 * (x d * x e))]

end AmericanCallFullSurfaceMinimaxFactor
