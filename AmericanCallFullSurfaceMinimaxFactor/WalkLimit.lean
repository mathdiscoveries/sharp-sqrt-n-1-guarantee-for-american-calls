/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.LocalLimit
public import AmericanCallFullSurfaceMinimaxFactor.Surface
public import AmericanCallFullSurfaceMinimaxFactor.WalkMoments
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# From the lattice walk to laws of paths

The walk is read at the dyadic times: at time `s` the number of steps is the integer part of `σ ^ 2
* s / (ϖ * δ ^ 2)`. The file proves that the marginal laws tend to the Black-Scholes laws as the
mesh tends to zero, by convergence of characteristic functions. It also proves that the law of the
path is a martingale law, and that a bound for randomised exercise of the walk gives the same bound
at the dyadic times.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

/-- The strike curve increases, so the strike at the last lattice time before `s` is at most the
strike at `s`. -/
theorem strikeCurve_monotoneOn {c : ℝ} {K y Θ : ℝ → ℝ} (h : IsStrikeCurve c K y Θ) :
    MonotoneOn K (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun v hv => (h.hasDerivAt v hv).continuousAt.continuousWithinAt) (fun v hv => ?_)
    fun v hv => ?_
  · rw [interior_Ioi] at hv; exact (h.hasDerivAt v hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hv
    rw [(h.hasDerivAt v hv).deriv]
    have := h.rate_pos v hv; have := h.y_lt v hv
    have : 0 < K v - y v := by linarith
    positivity

/-- **The marginal laws of the walk converge.** When the variance time of the step number tends to
`σ ^ 2 * s`, the law of the price of the walk tends to the Black-Scholes law at time `s`. -/
theorem walk_tendsto_bsLaw {ϖ : ℝ} (h0 : 0 < ϖ) (h1 : ϖ < 1) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0)) {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
    {P : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (P j)] {pos : ∀ j, ℕ → Ω j → ℤ}
    (hw : ∀ j, IsLatticeWalk ϖ (δ j) (P j) (pos j)) (σ : ℝ) (s : ℝ≥0) (n : ℕ → ℕ)
    (hn : Tendsto (fun j => n j * (ϖ * δ j ^ 2)) atTop (𝓝 (σ ^ 2 * s))) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun j => ∫ ω, f (Real.exp (pos j (n j) ω * δ j)) ∂P j) atTop
      (𝓝 (∫ y, f y ∂bsLaw σ s)) := by
  have hv : 0 ≤ σ ^ 2 * (s : ℝ) := by positivity
  have hm : ∀ j, Measurable fun ω => (pos j (n j) ω : ℝ) * δ j := fun j =>
    (measurable_of_countable fun i : ℤ => (i : ℝ) * δ j).comp ((hw j).measurable (n j))
  let μ : ℕ → ProbabilityMeasure ℝ := fun j => ⟨(P j).map fun ω => (pos j (n j) ω : ℝ) * δ j,
    (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).2 inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ :=
    ⟨gaussianReal (-(σ ^ 2 * s / 2)) (σ ^ 2 * (s : ℝ)).toNNReal, inferInstance⟩
  have hlim : Tendsto μ atTop (𝓝 μ₀) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ => ?_
    have h3 := latticeLaw_charFun h0 h1 hv δ n hδ hδ0 hn θ
    have h4 : charFun (μ₀ : Measure ℝ) θ =
        Complex.exp (-((σ ^ 2 * (s : ℝ) : ℝ) / 2) * θ * Complex.I -
          (σ ^ 2 * (s : ℝ) : ℝ) * θ ^ 2 / 2) := by
      change charFun (gaussianReal _ _) θ = _
      rw [charFun_gaussianReal, Real.coe_toNNReal _ hv]
      congr 1; push_cast; ring
    rw [h4]
    refine h3.congr fun j => ?_
    change _ = charFun ((P j).map _) θ
    rw [charFun_apply_real, integral_map (hm j).aemeasurable (by fun_prop),
      (hw j).integral_eq (n j) fun i : ℤ => Complex.exp (θ * ((i : ℝ) * δ j : ℝ) * Complex.I)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]; push_cast; rfl
  have h5 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
    (f.compContinuous ⟨Real.exp, Real.continuous_exp⟩)
  have h6 : ∫ y, f y ∂bsLaw σ s = ∫ x, f (Real.exp x) ∂(μ₀ : Measure ℝ) := by
    have e : (μ₀ : Measure ℝ) =
        (gaussianReal 0 s).map (fun x => σ * x + -(σ ^ 2 * s / 2)) := by
      have e1 := gaussianReal_map_const_mul (μ := 0) (v := s) σ
      have e2 := gaussianReal_map_add_const (μ := σ * 0)
        (v := NNReal.mk (σ ^ 2) (sq_nonneg _) * s) (-(σ ^ 2 * s / 2))
      rw [← e1, Measure.map_map (by fun_prop) (by fun_prop)] at e2
      change gaussianReal _ _ = _
      rw [show (fun x => σ * x + -(σ ^ 2 * s / 2)) =
        (fun x => x + -(σ ^ 2 * (s : ℝ) / 2)) ∘ (fun x => σ * x) from rfl, e2]
      congr 1
      · ring
      · ext; rw [Real.coe_toNNReal _ hv]; rfl
    rw [e, integral_map (by fun_prop) (by fun_prop), bsLaw,
      integral_map (measurable_bsMap σ s).aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  rw [h6]
  refine h5.congr fun j => ?_
  change ∫ x, f (Real.exp x) ∂(P j).map _ = _
  rw [integral_map (hm j).aemeasurable (by fun_prop)]

/-- The number of steps up to time `s`. -/
noncomputable def stepCount (σ ϖ δ : ℝ) (s : ℝ≥0) : ℕ := ⌊σ ^ 2 * s / (ϖ * δ ^ 2)⌋₊

/-- The path of the price at the dyadic times, read off the walk. -/
noncomputable def walkPath (σ ϖ δ : ℝ) {Ω : Type} (pos : ℕ → Ω → ℤ) (ω : Ω) (d : Dyadic₀) : ℝ :=
  Real.exp (pos (stepCount σ ϖ δ d.1) ω * δ)

theorem stepCount_mono {σ ϖ δ : ℝ} (h0 : 0 < ϖ) : Monotone (stepCount σ ϖ δ) := fun s t hst => by
  refine Nat.floor_mono ?_
  have : (s : ℝ) ≤ t := hst
  gcongr

theorem stepCount_mul_le {σ ϖ δ : ℝ} (h0 : 0 < ϖ) (hδ : 0 < δ) (s : ℝ≥0) :
    stepCount σ ϖ δ s * (ϖ * δ ^ 2) ≤ σ ^ 2 * s := by
  have hh : 0 < ϖ * δ ^ 2 := by positivity
  rw [← le_div_iff₀ hh]
  exact Nat.floor_le (by positivity)

theorem lt_stepCount_mul {σ ϖ δ : ℝ} (h0 : 0 < ϖ) (hδ : 0 < δ) (s : ℝ≥0) :
    σ ^ 2 * s < stepCount σ ϖ δ s * (ϖ * δ ^ 2) + ϖ * δ ^ 2 := by
  have hh : 0 < ϖ * δ ^ 2 := by positivity
  have := Nat.lt_floor_add_one (σ ^ 2 * s / (ϖ * δ ^ 2))
  rw [div_lt_iff₀ hh] at this
  rw [stepCount]; linarith

theorem tendsto_stepCount_mul {σ ϖ : ℝ} (h0 : 0 < ϖ) (δ : ℕ → ℝ) (hδ : ∀ j, 0 < δ j)
    (hδ0 : Tendsto δ atTop (𝓝 0)) (s : ℝ≥0) :
    Tendsto (fun j => stepCount σ ϖ (δ j) s * (ϖ * δ j ^ 2)) atTop (𝓝 (σ ^ 2 * s)) := by
  have h1 : Tendsto (fun j => σ ^ 2 * (s : ℝ) - ϖ * δ j ^ 2) atTop (𝓝 (σ ^ 2 * s)) := by
    simpa using tendsto_const_nhds.sub ((hδ0.pow 2).const_mul ϖ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun j => by have := lt_stepCount_mul (σ := σ) h0 (hδ j) s; simp only; linarith)
    fun j => stepCount_mul_le h0 (hδ j) s

section

variable {σ ϖ δ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {pos : ℕ → Ω → ℤ}

omit [IsProbabilityMeasure P] in
theorem measurable_walkPath (h : IsLatticeWalk ϖ δ P pos) : Measurable (walkPath σ ϖ δ pos) :=
  Measurable.of_eval fun _ =>
    (measurable_of_countable fun i : ℤ => Real.exp (i * δ)).comp (h.measurable _)

omit [MeasurableSpace Ω] in
/-- An event of the path up to time `d` is an event of the steps up to that time. -/
theorem measurable_walkPath_stepAlg (h0 : 0 < ϖ) (d : Dyadic₀) {ξ : (Dyadic₀ → ℝ) → ℝ}
    (hξ : Measurable[pathAlg d] ξ) :
    Measurable[stepAlg pos (stepCount σ ϖ δ d.1)] fun ω => ξ (walkPath σ ϖ δ pos ω) := by
  have : Measurable[stepAlg pos (stepCount σ ϖ δ d.1), pathAlg d] (walkPath σ ϖ δ pos) := by
    rw [pathAlg, measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    refine iSup_le fun e => ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun he => ?_
    rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
    exact (measurable_of_countable fun i : ℤ => Real.exp (i * δ)).comp
      (IsLatticeWalk.measurable_stepAlg pos (stepCount_mono h0 he))
  exact hξ.comp this

/-- The law of the path of the walk is a martingale law. -/
theorem isMartingaleLaw_walkPath (h : IsLatticeWalk ϖ δ P pos) (h0 : 0 < ϖ) :
    IsMartingaleLaw (P.map (walkPath σ ϖ δ pos)) := by
  have hm := measurable_walkPath (σ := σ) h
  refine ⟨fun d => ?_, fun d e hde ξ hξ hξ1 => ?_⟩
  · rw [integrable_map_measure (measurable_pi_apply d).aestronglyMeasurable hm.aemeasurable]
    exact h.integrable (fun i _ _ => Real.exp (i * δ)) (stepCount σ ϖ δ d.1) 0 0
  · have hξm : Measurable ξ := hξ.mono (iSup₂_le fun e _ =>
      (measurable_pi_apply e).comap_le) le_rfl
    rw [integral_map hm.aemeasurable (by fun_prop)]
    have hx := measurable_walkPath_stepAlg (σ := σ) (δ := δ) (pos := pos) h0 d hξ
    set m := stepCount σ ϖ δ d.1 with hmd
    have hle : m ≤ stepCount σ ϖ δ e.1 := stepCount_mono h0 hde
    have key : ∀ j, ∫ ω, (Real.exp (pos (m + j) ω * δ) - Real.exp (pos m ω * δ)) *
        ξ (walkPath σ ϖ δ pos ω) ∂P = 0 := by
      have hi : ∀ a b, Integrable (fun ω => (Real.exp (pos a ω * δ) - Real.exp (pos b ω * δ)) *
          ξ (walkPath σ ϖ δ pos ω)) P := fun a b =>
        (h.integrable (fun i j _ => Real.exp (i * δ) - Real.exp (j * δ)) a b 0).mul_bdd (c := 1)
          (hξm.comp hm).aestronglyMeasurable (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hξ1 _).1]; exact (hξ1 _).2)
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := h.mart (m + j) (fun ω => ξ (walkPath σ ϖ δ pos ω))
          (hx.mono (iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ≤ m + j) =>
            MeasurableSpace.comap (pos i) ⊤) i (by omega)) le_rfl) fun ω => hξ1 _
        rw [← add_zero (0 : ℝ)]
        nth_rewrite 1 [← h1]
        rw [← ih, ← integral_add (hi _ _) (hi _ _)]
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        simp only [← add_assoc]; ring
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have := key j
    rw [← hj] at this
    exact this

end

/-- The randomised exercise bound of the walk, read at the dyadic times. Several dyadic times may
belong to one step, so the weights of each step are added up. -/
theorem isExerciseBound_walkPath {σ c : ℝ} (hσ : 0 < σ) {K y Θ : ℝ → ℝ} (hK : IsStrikeCurve c K y Θ)
    {a b : ℝ≥0} (ha : 0 < a) {ϖ δ : ℝ} (h0 : 0 < ϖ) (hδ : 0 < δ) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {pos : ℕ → Ω → ℤ} (h : IsLatticeWalk ϖ δ P pos) {D : ℝ}
    (hD : ∀ ρ : ℕ → Ω → ℝ, (∀ n, Measurable[stepAlg pos n] (ρ n)) → (∀ n ω, 0 ≤ ρ n ω) →
      (∀ ω, ∑ n ∈ Finset.Icc (stepCount σ ϖ δ a) (stepCount σ ϖ δ b), ρ n ω ≤ 1) →
      ∑ n ∈ Finset.Icc (stepCount σ ϖ δ a) (stepCount σ ϖ δ b),
        ∫ ω, max (Real.exp (pos n ω * δ) - K (max (n * (ϖ * δ ^ 2)) (σ ^ 2 * a / 2))) 0 *
          ρ n ω ∂P ≤ D) :
    IsExerciseBound (fun s => K (σ ^ 2 * s)) a b D (P.map (walkPath σ ϖ δ pos)) := by
  classical
  intro M s ρ hs hsab hρ hρ0 hρ1
  have hm := measurable_walkPath (σ := σ) h
  have hρm : ∀ i, Measurable (ρ i) := fun i => (hρ i).mono (iSup₂_le fun e _ =>
    (measurable_pi_apply e).comap_le) le_rfl
  have hρb : ∀ i x, ρ i x ≤ 1 := fun i x =>
    (Finset.single_le_sum (fun j _ => hρ0 j x) (Finset.mem_univ i)).trans (hρ1 x)
  set I := Finset.Icc (stepCount σ ϖ δ a) (stepCount σ ϖ δ b) with hI
  let q : Fin M → ℕ := fun i => stepCount σ ϖ δ (s i).1
  have hq : ∀ i, q i ∈ I := fun i => Finset.mem_Icc.2
    ⟨stepCount_mono h0 (hsab i).1, stepCount_mono h0 (hsab i).2⟩
  let w : ℕ → Ω → ℝ := fun n ω => ∑ i, if q i = n then ρ i (walkPath σ ϖ δ pos ω) else 0
  let k : ℕ → ℝ := fun n => K (max (n * (ϖ * δ ^ 2)) (σ ^ 2 * a / 2))
  have hint : ∀ (n : ℕ) (z : ℝ) i, Integrable (fun ω => max (Real.exp (pos n ω * δ) - z) 0 *
      ρ i (walkPath σ ϖ δ pos ω)) P := fun n z i =>
    (h.integrable (fun j _ _ => max (Real.exp (j * δ) - z) 0) n 0 0).mul_bdd (c := 1)
      ((hρm i).comp hm).aestronglyMeasurable (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ0 i _)]; exact hρb i _)
  have h1 := hD w (fun n => ?_) (fun n ω => Finset.sum_nonneg fun i _ => ?_) fun ω => ?_
  · refine le_trans ?_ h1
    have h2 : ∀ n ∈ I, ∫ ω, max (Real.exp (pos n ω * δ) - k n) 0 * w n ω ∂P =
        ∑ i, if q i = n then ∫ ω, max (Real.exp (pos (q i) ω * δ) - k (q i)) 0 *
          ρ i (walkPath σ ϖ δ pos ω) ∂P else 0 := by
      intro n _
      have e : ∀ ω, max (Real.exp (pos n ω * δ) - k n) 0 * w n ω =
          ∑ i, if q i = n then max (Real.exp (pos n ω * δ) - k n) 0 *
            ρ i (walkPath σ ϖ δ pos ω) else 0 := fun ω => by
        simp only [w, Finset.mul_sum, mul_ite, mul_zero]
      simp_rw [e]
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rw [hi]
        · simp
      · intro i _
        split_ifs
        · exact hint n (k n) i
        · exact integrable_zero _ _ _
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (hq i)]
    rw [integral_map hm.aemeasurable (by
      have := hρm i
      have := measurable_pi_apply (X := fun _ : Dyadic₀ => ℝ) (s i)
      fun_prop)]
    refine integral_mono (hint _ _ i) (hint _ _ i) fun ω => ?_
    refine mul_le_mul_of_nonneg_right (max_le_max (sub_le_sub_left ?_ _) le_rfl) (hρ0 i _)
    have ha' : (0 : ℝ) < a := ha
    have hsa : (a : ℝ) ≤ (s i).1 := (hsab i).1
    have hs0 : (0 : ℝ) < (s i).1 := ha'.trans_le hsa
    refine (strikeCurve_monotoneOn hK) ?_ ?_ (max_le (stepCount_mul_le h0 hδ _) ?_)
    · exact lt_max_of_lt_right (by positivity)
    · exact Set.mem_Ioi.2 (by positivity)
    · nlinarith [mul_le_mul_of_nonneg_left hsa (sq_nonneg σ), mul_pos (pow_pos hσ 2) ha']
  · refine Finset.measurable_fun_sum _ fun i _ => ?_
    split_ifs with hi
    · rw [← hi]; exact measurable_walkPath_stepAlg h0 (s i) (hρ i)
    · exact measurable_const
  · split_ifs
    · exact hρ0 i _
    · exact le_rfl
  · simp only [w]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => ?_).trans (hρ1 (walkPath σ ϖ δ pos ω))
    rw [Finset.sum_ite_eq, ite_eq_left (hq i)]

end AmericanCallFullSurfaceMinimaxFactor
