/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.Independence.Integration

/-!
# Existence of Brownian motion

The Mathlib version used here defines Brownian motion but has no existence theorem. This file builds one with all paths
continuous. The examples in `Sanity.lean` and the Black-Scholes model need it.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Used to pass from finite sums of independent Gaussian variables to their limits in `L^2`. -/
theorem isClosed_centredGaussian {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsClosed {g : Lp ℝ 2 P | P.map g = gaussianReal 0 (‖g‖₊ ^ 2)} := by
  refine IsSeqClosed.isClosed fun g g₀ hg hlim => ?_
  have hmeas : ∀ f : Lp ℝ 2 P, AEMeasurable f P := fun f => (Lp.aestronglyMeasurable f).aemeasurable
  have hd : TendstoInDistribution (fun n => (g n : Ω → ℝ)) atTop (g₀ : Ω → ℝ) (fun _ => P) P :=
    (tendstoInMeasure_of_tendsto_Lp hlim).tendstoInDistribution (fun n => hmeas (g n))
  change P.map g₀ = gaussianReal 0 (‖g₀‖₊ ^ 2)
  have : IsProbabilityMeasure (P.map g₀) := (Measure.isProbabilityMeasure_map_iff (hmeas g₀)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun θ => ?_)
  refine tendsto_nhds_unique (hd.tendsto_charFun θ) ?_
  have : ∀ n, charFun (P.map (g n)) θ = Complex.exp (-(‖g n‖ ^ 2 * θ ^ 2 / 2 : ℝ)) := by
    intro n
    rw [show P.map (g n) = _ from hg n, charFun_gaussianReal]
    push_cast
    congr 1
    simp
  simp_rw [this]
  rw [charFun_gaussianReal]
  have h2 : (Complex.exp (θ * (0 : ℝ) * Complex.I - ((‖g₀‖₊ ^ 2 : ℝ≥0) : ℝ) * θ ^ 2 / 2)) =
      Complex.exp (-(‖g₀‖ ^ 2 * θ ^ 2 / 2 : ℝ)) := by
    push_cast
    congr 1
    simp
  rw [h2]
  have hn : Tendsto (fun n => ‖g n‖) atTop (𝓝 ‖g₀‖) := hlim.norm
  refine (Complex.continuous_exp.tendsto _).comp ?_
  exact (((((hn.pow 2).mul_const (θ ^ 2)).div_const 2).ofReal)).neg

/-- The Gaussian Hilbert space from which Brownian motion is built. -/
theorem exists_isonormal.{u} (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (J : E →ₗᵢ[ℝ] Lp ℝ 2 P), ∀ f, P.map (J f) = gaussianReal 0 (‖f‖₊ ^ 2) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  obtain ⟨Ω, m, P, Z, hZm, hZl, hZi, hP⟩ := exists_iid (ULift.{u} w) (gaussianReal 0 1)
  refine ⟨Ω, m, P, hP, ?_⟩
  have hL2 : ∀ i, MemLp (Z i) 2 P := fun i => (hZl i).hasGaussianLaw.memLp_two
  let z : w → Lp ℝ 2 P := fun i => (hL2 ⟨i⟩).toLp
  have hz : Orthonormal ℝ z := by
    classical
    rw [orthonormal_iff_ite]
    intro i j
    have h1 : inner ℝ (z i) (z j) = ∫ ω, Z ⟨i⟩ ω * Z ⟨j⟩ ω ∂P := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hL2 ⟨i⟩).coeFn_toLp, (hL2 ⟨j⟩).coeFn_toLp] with ω h1 h2
      simp only [z, h1, h2, RCLike.inner_apply, conj_trivial]
      ring
    have h0 : ∀ i, ∫ ω, Z i ω ∂P = 0 := fun i => by
      rw [(hZl i).integral_eq, integral_id_gaussianReal]
    rw [h1]
    split_ifs with hij
    · subst hij
      have := (hZl ⟨i⟩).variance_eq
      rw [variance_id_gaussianReal, variance_eq_integral (hZm _).aemeasurable, h0] at this
      simpa [sq] using this
    · have hne : (⟨i⟩ : ULift.{u} w) ≠ ⟨j⟩ := fun h => hij (congrArg ULift.down h)
      rw [(hZi.indepFun hne).integral_fun_mul_eq_mul_integral (hZm _).aestronglyMeasurable
        (hZm _).aestronglyMeasurable, h0, zero_mul]
  let J : E →ₗᵢ[ℝ] Lp ℝ 2 P :=
    (hz.orthogonalFamily.linearIsometry).comp b.repr.toLinearIsometry
  refine ⟨J, fun f => ?_⟩
  have hsum : HasSum (fun i => b.repr f i • z i) (J f) := by
    have := hz.orthogonalFamily.hasSum_linearIsometry (b.repr f)
    simpa [J] using this
  have hfin : ∀ s : Finset w, P.map (∑ i ∈ s, b.repr f i • z i : Lp ℝ 2 P) =
      gaussianReal 0 (‖∑ i ∈ s, b.repr f i • z i‖₊ ^ 2) := by
    intro s
    set g : Lp ℝ 2 P := ∑ i ∈ s, b.repr f i • z i with hg
    have hae : (g : Ω → ℝ) =ᵐ[P] fun ω => ∑ i : s, (b.repr f i) • Z ⟨i.1⟩ ω := by
      have h1 : (g : Ω → ℝ) =ᵐ[P] fun ω => ∑ i ∈ s, (b.repr f i • z i : Lp ℝ 2 P) ω := by
        rw [hg]
        filter_upwards [Lp.coeFn_finsetSum s (fun i => b.repr f i • z i)] with ω h
        rw [h, Finset.sum_apply]
      have h2 : ∀ᵐ ω ∂P, ∀ i ∈ s, (b.repr f i • z i : Lp ℝ 2 P) ω = b.repr f i • Z ⟨i⟩ ω := by
        rw [Finset.eventually_all]
        intro i _
        filter_upwards [Lp.coeFn_smul (b.repr f i) (z i), (hL2 ⟨i⟩).coeFn_toLp] with ω h3 h4
        rw [h3, Pi.smul_apply, h4]
      filter_upwards [h1, h2] with ω h3 h4
      rw [h3, Finset.sum_congr rfl h4, ← Finset.sum_coe_sort s]
    have hG : HasGaussianLaw (fun ω => ∑ i : s, (b.repr f i) • Z ⟨i.1⟩ ω) P := by
      refine iIndepFun.hasGaussianLaw_fun_sum (fun i => (hZl _).hasGaussianLaw.fun_smul _) ?_
      have hinj : Function.Injective (fun i : s => (⟨i.1⟩ : ULift.{u} w)) := fun a b h =>
        Subtype.ext (congrArg ULift.down h)
      exact (hZi.precomp hinj).comp (fun i x => (b.repr f i) • x) (fun i => by fun_prop)
    have hG' : HasGaussianLaw (g : Ω → ℝ) P := hG.congr hae.symm
    rw [hG'.map_eq_gaussianReal]
    have hint : ∫ ω, g ω ∂P = 0 := by
      rw [integral_congr_ae hae, integral_finsetSum]
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [integral_smul, (hZl _).integral_eq, integral_id_gaussianReal, smul_zero]
      · exact fun i _ => ((hL2 ⟨i.1⟩).integrable one_le_two).smul (b.repr f i.1)
    have hvar : Var[g; P] = ‖g‖ ^ 2 := by
      rw [variance_eq_integral (Lp.aestronglyMeasurable g).aemeasurable, hint,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [sq]
    rw [hint, hvar]
    congr 1
    ext
    simp
  have hmem := (isClosed_centredGaussian P).mem_of_tendsto hsum
    (Eventually.of_forall fun s => hfin s)
  have : ‖J f‖₊ = ‖f‖₊ := J.nnnorm_map f
  rw [← this]
  exact hmem

/-- Brownian motion before a continuous version is chosen: the image of the indicators of `(0, s]`. -/
theorem exists_preBrownian.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ s, StronglyMeasurable (X s)) ∧ IsPreBrownianReal X P := by
  obtain ⟨Ω, m, P, hP, J, hJ⟩ := exists_isonormal.{u} (Lp ℝ 2 (volume : Measure ℝ))
  have hfin : ∀ s : ℝ≥0, volume (Set.Ioc (0 : ℝ) s) ≠ ∞ := fun s => by simp
  let e : ℝ≥0 → Lp ℝ 2 (volume : Measure ℝ) := fun s =>
    indicatorConstLp 2 measurableSet_Ioc (hfin s) (1 : ℝ)
  refine ⟨Ω, m, P, fun s => (J (e s) : Ω → ℝ), hP, fun s => Lp.stronglyMeasurable _, ?_⟩
  have hgauss : ∀ f, HasGaussianLaw (J f : Ω → ℝ) P := fun f =>
    ⟨(Lp.aestronglyMeasurable _).aemeasurable, by rw [hJ f]; infer_instance⟩
  have hmean : ∀ f, ∫ ω, J f ω ∂P = 0 := fun f => by
    have : HasLaw (J f : Ω → ℝ) (gaussianReal 0 (‖f‖₊ ^ 2)) P :=
      ⟨(Lp.aestronglyMeasurable _).aemeasurable, hJ f⟩
    rw [this.integral_eq, integral_id_gaussianReal]
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ⟨fun I => ?_⟩ (fun s => hmean _) ?_
  · classical
    have hae : AEMeasurable (fun ω => I.restrict (fun s => (J (e s) : Ω → ℝ) ω)) P :=
      AEMeasurable.of_eval fun i => (Lp.aestronglyMeasurable (J (e i))).aemeasurable
    refine ⟨hae, isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
    have hL : (fun ω => L (I.restrict (fun s => (J (e s) : Ω → ℝ) ω))) =ᵐ[P]
        (J (∑ i : I, L (Pi.single i 1) • e i) : Ω → ℝ) := by
      have h1 : (J (∑ i : I, L (Pi.single i 1) • e i) : Ω → ℝ) =ᵐ[P]
          fun ω => ∑ i : I, (L (Pi.single i 1) • J (e i) : Lp ℝ 2 P) ω := by
        rw [map_sum]
        simp_rw [map_smul]
        filter_upwards [Lp.coeFn_finsetSum Finset.univ
          (fun i : I => (L (Pi.single i 1) • J (e i) : Lp ℝ 2 P))] with ω h
        rw [h, Finset.sum_apply]
      have h2 : ∀ᵐ ω ∂P, ∀ i : I, (L (Pi.single i 1) • J (e i) : Lp ℝ 2 P) ω =
          L (Pi.single i 1) • J (e i) ω := ae_all_iff.2 fun i => Lp.coeFn_smul _ _
      filter_upwards [h1, h2] with ω h3 h4
      rw [h3]
      simp_rw [h4]
      conv_lhs => rw [← Finset.univ_sum_single (I.restrict (fun s => (J (e s) : Ω → ℝ) ω))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (I.restrict (fun s => (J (e s) : Ω → ℝ) ω) i) : I → ℝ) =
          (J (e i) ω) • Pi.single i (1 : ℝ) := by
        ext j; by_cases h : j = i
        · subst h; simp
        · simp [h]
      rw [this, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    refine ⟨0, ‖∑ i : I, L (Pi.single i 1) • e i‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hae]
    exact (Measure.map_congr hL).trans (hJ _)
  · intro s t hst
    rw [covariance_eq_sub (hgauss _).memLp_two (hgauss _).memLp_two, hmean, hmean]
    have h1 : ∫ ω, ((J (e s) : Ω → ℝ) * (J (e t) : Ω → ℝ)) ω ∂P = inner ℝ (J (e s)) (J (e t)) := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp [mul_comm]
    rw [h1, J.inner_map_map]
    simp only [e]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
      (hfin s) (hfin t)]
    rw [Set.inter_eq_left.2 (Set.Ioc_subset_Ioc_right (by exact_mod_cast hst))]
    simp [Measure.real]

/-- The fourth-moment bound behind the continuity of Brownian paths. -/
theorem gaussian_tail (v : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    (gaussianReal 0 v) {x | a < |x|} ≤
      ENNReal.ofReal ((∫ x, x ^ 4 ∂gaussianReal 0 1) * v ^ 2 / a ^ 4) := by
  have h4 : ∫ x, x ^ 4 ∂gaussianReal 0 v = (∫ x, x ^ 4 ∂gaussianReal 0 1) * v ^ 2 := by
    have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(v : ℝ))
    have hv : NNReal.mk (√(v : ℝ) ^ 2) (sq_nonneg _) * 1 = v := by
      ext; simp
    rw [mul_zero, hv] at h
    rw [← h, integral_map (by fun_prop) (by fun_prop), ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have : √(v : ℝ) ^ 4 = (v : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (NNReal.coe_nonneg v)]
    simp only [mul_pow, this]
    ring
  have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := v) 4).integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun x => ?_)
    simp [Even.pow_abs (show Even 4 by decide)]
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 v) (f := fun x : ℝ => x ^ 4)
    (ae_of_all _ fun x => by positivity) hint (a ^ 4)
  rw [h4] at hM
  have hsub : {x : ℝ | a < |x|} ⊆ {x | a ^ 4 ≤ x ^ 4} := fun x hx => by
    have : a ^ 4 ≤ |x| ^ 4 := pow_le_pow_left₀ ha.le (le_of_lt hx) 4
    simpa [Even.pow_abs (show Even 4 by decide)] using this
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hM

/-- The dyadic number `j / 2 ^ m`. -/
noncomputable def dyad (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ m

theorem dyad_succ_dist (m j : ℕ) : nndist (dyad m (j + 1) : ℝ) (dyad m j : ℝ) = 1 / 2 ^ m := by
  ext
  simp only [dyad, coe_nndist, Real.dist_eq]
  push_cast
  rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]

/-- Kolmogorov's continuity argument on dyadic numbers, for a process with a fourth-moment tail bound
on a set `S₀` of times that contains the dyadic numbers. The values at other times play no role. It
serves the Brownian motion below, with every time in `S₀`, and the model with continuous paths, which
is first built at the dyadic times only. -/
theorem exists_continuous_modification_on.{u} {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ s, StronglyMeasurable (X s))
    (S₀ : Set ℝ≥0) (hS₀ : ∀ n j, dyad n j ∈ S₀) {C : ℝ} (hC0 : 0 ≤ C)
    (htail : ∀ s ∈ S₀, ∀ t ∈ S₀, ∀ a : ℝ, 0 < a → P {ω | a < |X s ω - X t ω|} ≤
      ENNReal.ofReal (C * (nndist (s : ℝ) t : ℝ) ^ 2 / a ^ 4)) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ s, StronglyMeasurable (W s)) ∧ (∀ ω, Continuous fun s => W s ω) ∧
      ∀ s ∈ S₀, X s =ᵐ[P] W s := by
  classical
  set r : ℝ := 9 / 10 with hr
  -- good set
  let D : ℕ → ℕ → Set Ω := fun K n =>
    {ω | ∃ j < K * 2 ^ n, r ^ n < |X (dyad n (j + 1)) ω - X (dyad n j) ω|}
  have hD : ∀ K, ∑' n, P (D K n) ≠ ∞ := by
    intro K
    have hb : ∀ n, P (D K n) ≤ ENNReal.ofReal (K * C * (1 / (2 * r ^ 4)) ^ n) := by
      intro n
      have h1 : D K n = ⋃ j ∈ Finset.range (K * 2 ^ n),
          {ω | r ^ n < |X (dyad n (j + 1)) ω - X (dyad n j) ω|} := by
        ext ω; simp [D]
      rw [h1]
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ =>
        htail _ (hS₀ _ _) _ (hS₀ _ _) (r ^ n) (by positivity)).trans ?_
      simp_rw [dyad_succ_dist]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      push_cast
      have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
      have h3 : r ^ n ≠ 0 := by positivity
      have h5 : (2 * r ^ 4) ^ n = 2 ^ n * (r ^ n) ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4 n]
      rw [one_div_pow (2 * r ^ 4), h5]
      field_simp
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    have hs : Summable fun n : ℕ => K * C * (1 / (2 * r ^ 4)) ^ n :=
      (summable_geometric_of_lt_one (by positivity) (by rw [hr]; norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
    exact ENNReal.ofReal_ne_top
  let G : Set Ω := {ω | ∀ K : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ j < K * 2 ^ n,
    |X (dyad n (j + 1)) ω - X (dyad n j) ω| ≤ r ^ n}
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    have : ∀ᵐ ω ∂P, ∀ K, ∀ᶠ n in atTop, ω ∉ D K n :=
      ae_all_iff.2 fun K => ae_eventually_notMem (hD K)
    filter_upwards [this] with ω hω K
    obtain ⟨M, hM⟩ := eventually_atTop.1 (hω K)
    refine ⟨M, fun n hn j hj => ?_⟩
    have := hM n hn
    simp only [D, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at this
    exact this j hj
  have hGm : MeasurableSet G := by
    have : G = ⋂ K : ℕ, ⋃ M : ℕ, ⋂ n : ℕ, ⋂ _ : M ≤ n, ⋂ j : ℕ, ⋂ _ : j < K * 2 ^ n,
        {ω | |X (dyad n (j + 1)) ω - X (dyad n j) ω| ≤ r ^ n} := by
      ext ω; simp [G]
    rw [this]
    refine .iInter fun K => .iUnion fun M => .iInter fun n => .iInter fun _ => .iInter fun j =>
      .iInter fun _ => ?_
    exact measurableSet_le (measurable_norm.comp ((hXm _).measurable.sub (hXm _).measurable)) measurable_const
  -- approximations
  let S : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => X (dyad n ⌊2 ^ n * t⌋₊) ω
  have hstep : ∀ (n : ℕ) (t : ℝ≥0), dyad (n + 1) ⌊2 ^ (n + 1) * t⌋₊ = dyad n ⌊2 ^ n * t⌋₊ ∨
      dyad (n + 1) ⌊2 ^ (n + 1) * t⌋₊ = dyad (n + 1) (2 * ⌊2 ^ n * t⌋₊ + 1) := by
    intro n t
    have h1 : (⌊2 ^ n * t⌋₊ : ℝ≥0) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
    have h2 : 2 ^ n * t < ⌊2 ^ n * t⌋₊ + 1 := Nat.lt_floor_add_one _
    have h3 : 2 * ⌊2 ^ n * t⌋₊ ≤ ⌊2 ^ (n + 1) * t⌋₊ := by
      refine Nat.le_floor ?_
      push_cast
      calc (2 : ℝ≥0) * ⌊2 ^ n * t⌋₊ ≤ 2 * (2 ^ n * t) := by gcongr
        _ = 2 ^ (n + 1) * t := by ring
    have h4 : ⌊2 ^ (n + 1) * t⌋₊ < 2 * ⌊2 ^ n * t⌋₊ + 2 := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      calc (2 : ℝ≥0) ^ (n + 1) * t = 2 * (2 ^ n * t) := by ring
        _ < 2 * (⌊2 ^ n * t⌋₊ + 1) := by gcongr
        _ = _ := by ring
    rcases Nat.lt_or_ge ⌊2 ^ (n + 1) * t⌋₊ (2 * ⌊2 ^ n * t⌋₊ + 1) with h | h
    · left
      have : ⌊2 ^ (n + 1) * t⌋₊ = 2 * ⌊2 ^ n * t⌋₊ := by omega
      rw [this]
      simp only [dyad]
      push_cast
      rw [pow_succ', mul_div_mul_left _ _ two_ne_zero]
    · right
      have : ⌊2 ^ (n + 1) * t⌋₊ = 2 * ⌊2 ^ n * t⌋₊ + 1 := by omega
      rw [this]
  have hdd : ∀ n j : ℕ, dyad (n + 1) (2 * j) = dyad n j := fun n j => by
    simp only [dyad]; push_cast; rw [pow_succ', mul_div_mul_left _ _ two_ne_zero]
  have hSstep : ∀ ω ∈ G, ∀ K : ℕ, ∃ M : ℕ, ∀ n, M ≤ n → ∀ t : ℝ≥0, t < K →
      |S (n + 1) t ω - S n t ω| ≤ r ^ (n + 1) := by
    intro ω hω K
    obtain ⟨M, hM⟩ := hω K
    refine ⟨M, fun n hn t ht => ?_⟩
    have hfl : ⌊2 ^ n * t⌋₊ < K * 2 ^ n := by
      rw [Nat.floor_lt (by positivity)]
      push_cast
      rw [mul_comm]
      gcongr
    simp only [S]
    rcases hstep n t with h | h
    · rw [h, sub_self, abs_zero]; positivity
    · rw [h, ← hdd n]
      refine hM (n + 1) (by omega) _ ?_
      rw [pow_succ]
      nlinarith
  have hr0 : 0 < r := by rw [hr]; norm_num
  have hr1 : r < 1 := by rw [hr]; norm_num
  have hbound : ∀ ω ∈ G, ∀ K : ℕ, ∃ M : ℕ, ∀ t : ℝ≥0, t < K → ∃ l : ℝ,
      Tendsto (fun n => S n t ω) atTop (𝓝 l) ∧ ∀ n, M ≤ n → |S n t ω - l| ≤ r ^ n / (1 - r) := by
    intro ω hω K
    obtain ⟨M, hM⟩ := hSstep ω hω K
    refine ⟨M, fun t ht => ?_⟩
    have hgeo : ∀ n, dist (S (M + n) t ω) (S (M + (n + 1)) t ω) ≤ r ^ M * r ^ n := by
      intro n
      rw [dist_comm, Real.dist_eq]
      refine (hM (M + n) (by omega) t ht).trans ?_
      rw [← pow_add]
      exact pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r _ hr1 hgeo)
    refine ⟨l, ?_, fun n hn => ?_⟩
    · have : Tendsto (fun n => S (n + M) t ω) atTop (𝓝 l) := by simpa [add_comm] using hl
      exact (tendsto_add_atTop_iff_nat M).1 this
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
      have := dist_le_of_le_geometric_of_tendsto r _ hr1 hgeo hl p
      rwa [Real.dist_eq, ← pow_add] at this
  let W : ℝ≥0 → Ω → ℝ := fun t => G.indicator (fun ω => limUnder atTop (fun n => S n t ω))
  have hWlim : ∀ ω ∈ G, ∀ t, Tendsto (fun n => S n t ω) atTop (𝓝 (W t ω)) := by
    intro ω hω t
    obtain ⟨K, hK⟩ := exists_nat_gt t
    obtain ⟨M, hM⟩ := hbound ω hω K
    obtain ⟨l, hl, -⟩ := hM t hK
    simp only [W, Set.indicator_of_mem hω]
    rwa [hl.limUnder_eq]
  have hWb : ∀ ω ∈ G, ∀ K : ℕ, ∃ M : ℕ, ∀ t : ℝ≥0, t < K → ∀ n, M ≤ n →
      |S n t ω - W t ω| ≤ r ^ n / (1 - r) := by
    intro ω hω K
    obtain ⟨M, hM⟩ := hbound ω hω K
    refine ⟨M, fun t ht n hn => ?_⟩
    obtain ⟨l, hl, hb⟩ := hM t ht
    rw [tendsto_nhds_unique (hWlim ω hω t) hl]
    exact hb n hn
  refine ⟨W, fun s => ?_, fun ω => ?_, fun s hs₀ => ?_⟩
  · exact (StronglyMeasurable.limUnder fun n => hXm _).indicator hGm
  · by_cases hω : ω ∈ G
    swap
    · have : (fun s => W s ω) = fun _ => 0 := by
        funext s; simp only [W, Set.indicator_of_notMem hω]
      rw [this]; exact continuous_const
    rw [Metric.continuous_iff]
    intro t ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (t + 1)
    obtain ⟨M₁, hM₁⟩ := hWb ω hω K
    obtain ⟨M₂, hM₂⟩ := hω K
    have hlim : Tendsto (fun n : ℕ => r ^ n / (1 - r) + r ^ n + r ^ n / (1 - r)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      simpa using ((h.div_const (1 - r)).add h).add (h.div_const (1 - r))
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
      ((eventually_ge_atTop M₁).and (eventually_ge_atTop M₂))).exists
    have hclose : ∀ a b : ℝ≥0, a ≤ b → b < K → b < a + 1 / 2 ^ n → |S n b ω - S n a ω| ≤ r ^ n := by
      intro a b hab hb hba
      have h1 : ⌊2 ^ n * a⌋₊ ≤ ⌊2 ^ n * b⌋₊ := Nat.floor_mono (by gcongr)
      have h2 : ⌊2 ^ n * b⌋₊ < ⌊2 ^ n * a⌋₊ + 2 := by
        rw [Nat.floor_lt (by positivity)]
        push_cast
        have h3 : 2 ^ n * a < ⌊2 ^ n * a⌋₊ + 1 := Nat.lt_floor_add_one _
        calc 2 ^ n * b < 2 ^ n * (a + 1 / 2 ^ n) := by gcongr
          _ = 2 ^ n * a + 1 := by field_simp
          _ < ⌊2 ^ n * a⌋₊ + 1 + 1 := by gcongr
          _ = _ := by ring
      have hfl : ⌊2 ^ n * b⌋₊ < K * 2 ^ n := by
        rw [Nat.floor_lt (by positivity)]
        push_cast
        rw [mul_comm]
        gcongr
      simp only [S]
      rcases Nat.lt_or_ge ⌊2 ^ n * a⌋₊ ⌊2 ^ n * b⌋₊ with h | h
      · have : ⌊2 ^ n * b⌋₊ = ⌊2 ^ n * a⌋₊ + 1 := by omega
        rw [this]
        exact hM₂ n hn3 _ (by omega)
      · have : ⌊2 ^ n * b⌋₊ = ⌊2 ^ n * a⌋₊ := by omega
        rw [this, sub_self, abs_zero]; positivity
    refine ⟨1 / 2 ^ n, by positivity, fun s hs => ?_⟩
    have hs' : |(s : ℝ) - t| < 1 / 2 ^ n := by rwa [NNReal.dist_eq] at hs
    have hp1 : (1 : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one (by positivity)]; exact one_le_pow₀ one_le_two
    have hsK : s < K := by
      have : (s : ℝ) < K := by
        have h5 : ((t + 1 : ℝ≥0) : ℝ) < (K : ℝ) := by exact_mod_cast hK
        push_cast at h5
        linarith [(abs_lt.1 hs').2]
      exact_mod_cast this
    have htK : t < K := lt_of_le_of_lt (by simp) hK
    have hmid : |S n s ω - S n t ω| ≤ r ^ n := by
      rcases le_total t s with h | h
      · refine hclose t s h hsK ?_
        rw [← NNReal.coe_lt_coe]; push_cast; linarith [(abs_lt.1 hs').2]
      · rw [abs_sub_comm]
        refine hclose s t h htK ?_
        rw [← NNReal.coe_lt_coe]; push_cast; linarith [(abs_lt.1 hs').1]
    have e1 := hM₁ s hsK n hn2
    have e2 := hM₁ t htK n hn2
    rw [Real.dist_eq]
    rw [abs_le] at e1 e2 hmid
    rw [abs_lt]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, hmid.1, hmid.2]
  · have hB : ∑' n, P {ω | r ^ n < |X (dyad n ⌊2 ^ n * s⌋₊) ω - X s ω|} ≠ ∞ := by
      have hb : ∀ n, P {ω | r ^ n < |X (dyad n ⌊2 ^ n * s⌋₊) ω - X s ω|} ≤
          ENNReal.ofReal (C * (1 / (4 * r ^ 4)) ^ n) := by
        intro n
        refine (htail _ (hS₀ _ _) _ hs₀ _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hdist : (nndist ((dyad n ⌊2 ^ n * s⌋₊ : ℝ≥0) : ℝ) (s : ℝ) : ℝ) ≤ 1 / 2 ^ n := by
          rw [coe_nndist, Real.dist_eq, abs_sub_comm]
          have h1 : (⌊2 ^ n * s⌋₊ : ℝ) ≤ 2 ^ n * s := by
            exact_mod_cast Nat.floor_le (a := (2 : ℝ≥0) ^ n * s) (by positivity)
          have h2 : (2 : ℝ) ^ n * s < ⌊2 ^ n * s⌋₊ + 1 := by
            exact_mod_cast Nat.lt_floor_add_one ((2 : ℝ≥0) ^ n * s)
          have h3 : (s : ℝ) - ((dyad n ⌊2 ^ n * s⌋₊ : ℝ≥0) : ℝ) =
              (2 ^ n * s - ⌊2 ^ n * s⌋₊) / 2 ^ n := by
            simp only [dyad]; push_cast; field_simp
          rw [h3, abs_of_nonneg (div_nonneg (by linarith) (by positivity))]
          gcongr
          linarith
        calc C * (nndist ((dyad n ⌊2 ^ n * s⌋₊ : ℝ≥0) : ℝ) (s : ℝ) : ℝ) ^ 2 / (r ^ n) ^ 4
            ≤ C * (1 / 2 ^ n) ^ 2 / (r ^ n) ^ 4 := by gcongr
          _ = C * (1 / (4 * r ^ 4)) ^ n := by
              have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
              have h3 : r ^ n ≠ 0 := by positivity
              have h5 : (4 * r ^ 4) ^ n = (2 ^ n) ^ 2 * (r ^ n) ^ 4 := by
                rw [mul_pow, ← pow_mul r, ← pow_mul r, mul_comm 4 n,
                  show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul (2 : ℝ) n 2]
              rw [one_div_pow (4 * r ^ 4), h5]
              field_simp
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
      have hs : Summable fun n : ℕ => C * (1 / (4 * r ^ 4)) ^ n :=
        (summable_geometric_of_lt_one (by positivity) (by rw [hr]; norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hGae, ae_eventually_notMem hB] with ω hω hev
    refine tendsto_nhds_unique ?_ (hWlim ω hω s)
    have h0 : Tendsto (fun n => S n s ω - X s ω) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
      filter_upwards [hev] with n hn
      simpa [S] using hn
    simpa using h0.add_const (X s ω)

/-- The Brownian case of the continuity argument: the increments are normal, and the fourth moment of
the standard normal law gives the tail bound at all times. -/
theorem exists_continuous_modification.{u} {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hXm : ∀ s, StronglyMeasurable (X s))
    (hX : ∀ s t, HasLaw (X s - X t) (gaussianReal 0 (nndist (s : ℝ) t)) P) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ s, StronglyMeasurable (W s)) ∧ (∀ ω, Continuous fun s => W s ω) ∧
      ∀ s, X s =ᵐ[P] W s := by
  obtain ⟨W, h1, h2, h3⟩ := exists_continuous_modification_on P X hXm Set.univ
    (fun _ _ => Set.mem_univ _) (C := ∫ x, x ^ 4 ∂gaussianReal 0 1)
    (integral_nonneg fun x => by positivity) fun s _ t _ a ha => by
      have hset : MeasurableSet {x : ℝ | a < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
      have := (hX s t).measure_eq hset
      simp only [Pi.sub_apply] at this
      rw [this]
      exact gaussian_tail _ ha
  exact ⟨W, h1, h2, fun s => h3 s (Set.mem_univ s)⟩

/-- A standard Brownian motion with every path continuous, on a sample space in any universe. -/
theorem exists_brownian.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
      (∀ s, StronglyMeasurable (W s)) ∧ (∀ ω, Continuous fun s => W s ω) ∧ IsBrownianReal W P := by
  obtain ⟨Ω, m, P, X, hP, hXm, hX⟩ := exists_preBrownian.{u}
  obtain ⟨W, hW, hc, hXW⟩ := exists_continuous_modification P X hXm fun s t => hX.hasLaw_sub s t
  exact ⟨Ω, m, P, W, hW, hc, ⟨hX.congr hXW, ae_of_all _ hc⟩⟩

end AmericanCallFullSurfaceMinimaxFactor
