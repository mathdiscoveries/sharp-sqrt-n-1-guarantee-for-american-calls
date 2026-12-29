/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Blocks
public import AmericanCallFullSurfaceMinimaxFactor.PathLimit
public import AmericanCallFullSurfaceMinimaxFactor.Walk
public import AmericanCallFullSurfaceMinimaxFactor.WalkLimit

/-!
# Approximating laws of paths

`exists_approx` runs the lattice walk with excursions along a sequence of meshes that tends to zero,
with the laziness `ϖ` fixed. The result is a sequence of laws of paths on the dyadic times. It
satisfies the hypotheses of `exists_limit_law`, and a fourth moment bound for the increments whose
constant depends on `ε`.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

/-- **Approximation.** For every `ε > 0` there are martingale laws of paths whose marginals converge
to the Black-Scholes laws. Under each of them, randomised exercise at finitely many dyadic times in
`[a, b]` against the strike curve is worth at most `c + ε`. The fourth moments of the increments
satisfy the bound that Kolmogorov's criterion needs, up to an error `η j` that tends to zero. -/
theorem exists_approx {σ c : ℝ} (hσ : 0 < σ) {K y Θ : ℝ → ℝ} (h : IsStrikeCurve c K y Θ) {a b : ℝ≥0}
    (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (η : ℕ → ℝ) (Q : ℕ → ProbabilityMeasure (Dyadic₀ → ℝ)),
      0 ≤ C ∧ Tendsto η atTop (𝓝 0) ∧
      (∀ (d : Dyadic₀) (f : BoundedContinuousFunction ℝ ℝ),
        Tendsto (fun j => ∫ x, f (x d) ∂(Q j : Measure (Dyadic₀ → ℝ))) atTop
          (𝓝 (∫ y, f y ∂bsLaw σ d.1))) ∧
      (∀ d : Dyadic₀, ∃ B : ℝ, ∀ j,
        Integrable (fun x : Dyadic₀ → ℝ => x d ^ 4) (Q j : Measure (Dyadic₀ → ℝ)) ∧
        ∫ x, x d ^ 4 ∂(Q j : Measure (Dyadic₀ → ℝ)) ≤ B) ∧
      (∀ j, IsMartingaleLaw (Q j : Measure (Dyadic₀ → ℝ))) ∧
      (∀ j, IsExerciseBound (fun s => K (σ ^ 2 * s)) a b (c + ε)
        (Q j : Measure (Dyadic₀ → ℝ))) ∧
      ∀ d e : Dyadic₀, d.1 ≤ b → e.1 ≤ b → ∀ j,
        ∫ x, (x d - x e) ^ 4 ∂(Q j : Measure (Dyadic₀ → ℝ)) ≤
          C * (|(d.1 : ℝ) - e.1| + η j) ^ 2 := by
  have hσ2 : 0 < σ ^ 2 := pow_pos hσ 2
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := ha.trans hab
  obtain ⟨ϖ, h0, h1, δ₀, hδ₀, hin⟩ := exists_walkInput h (a := σ ^ 2 * a) (b := σ ^ 2 * b)
    (mul_pos hσ2 ha') (mul_lt_mul_of_pos_left hab hσ2) (half_pos hε)
  -- the meshes
  let δ : ℕ → ℝ := fun j => min δ₀ 1 / ((j : ℝ) + 2)
  have hmin : 0 < min δ₀ 1 := lt_min hδ₀ one_pos
  have hδ : ∀ j, 0 < δ j := fun j => by positivity
  have hδlt : ∀ j, δ j < min δ₀ 1 := fun j => by
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hδ1 : ∀ j, δ j ≤ 1 := fun j => (hδlt j).le.trans (min_le_right _ _)
  have hδ0 : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose ℓ g last R hinp herr using fun j => hin (δ j) (hδ j) ((hδlt j).trans_le (min_le_left _ _))
  choose Ω mΩ P hP pos hpos hz hst hlaw hmart hstar using fun j => exists_walk (hinp j)
  have hw : ∀ j, IsLatticeWalk ϖ (δ j) (P j) (pos j) := fun j =>
    ⟨hpos j, hz j, hst j, hlaw j, hmart j⟩
  have hη : Tendsto (fun j => ϖ * δ j ^ 2) atTop (𝓝 0) := by
    simpa using (hδ0.pow 2).const_mul ϖ
  -- the fourth moments
  have hM : ∀ (s : ℝ≥0) j (n : ℕ), n ≤ stepCount σ ϖ (δ j) s →
      ∫ ω, Real.exp (pos j n ω * δ j) ^ 4 ∂P j ≤ Real.exp (7 * Real.exp 7 * (σ ^ 2 * s)) := by
    intro s j n hn
    refine ((hw j).integral_pow_four_le h0 h1.le (hδ j) (hδ1 j) n).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (stepCount_mul_le (σ := σ) h0 (hδ j) s))
      (by positivity)
    have : (n : ℝ) ≤ stepCount σ ϖ (δ j) s := Nat.cast_le.2 hn
    have := hδ j
    gcongr
  -- the value of the final payoff
  have hfin : ∀ᶠ j in atTop, ∫ ω, max (Real.exp (pos j (stepCount σ ϖ (δ j) b) ω * δ j) -
      K (max (stepCount σ ϖ (δ j) b * (ϖ * δ j ^ 2)) (σ ^ 2 * a / 2))) 0 ∂P j ≤ c + ε / 2 := by
    set κ := K (σ ^ 2 * b) with hκ
    let Z : ∀ j, Ω j → ℝ := fun j ω => Real.exp (pos j (stepCount σ ϖ (δ j) b) ω * δ j)
    have hZm : ∀ j, Measurable (Z j) := fun j =>
      (measurable_of_countable fun i : ℤ => Real.exp (i * δ j)).comp (hpos j _)
    have hprob : ∀ j, IsProbabilityMeasure ((P j).map (Z j)) := fun j =>
      (Measure.isProbabilityMeasure_map_iff (hZm j).aemeasurable).2 inferInstance
    have hi4 : ∀ j, Integrable (fun ω => Z j ω ^ 4) (P j) := fun j =>
      (hw j).integrable (fun i _ _ => Real.exp (i * δ j) ^ 4) _ 0 0
    have t1 := (weakLimit_tendsto_integral (μ := fun j => (P j).map (Z j)) (ν := bsLaw σ b)
      (F := atTop) (f := fun y => max (y - κ) 0) (G := fun y => y ^ 4 + (1 + 2 * κ ^ 2))
      (fun f => by
        refine (walk_tendsto_bsLaw h0 h1 δ hδ hδ0 hw σ b _
          (tendsto_stepCount_mul h0 δ hδ hδ0 b) f).congr fun j => ?_
        rw [integral_map (hZm j).aemeasurable f.continuous.aestronglyMeasurable])
      (by fun_prop) (by fun_prop) (fun y => ?_) (fun j => ?_)
      (B := Real.exp (7 * Real.exp 7 * (σ ^ 2 * b)) + (1 + 2 * κ ^ 2)) fun j => ?_).2
    rotate_left
    · have h3 : max (y - κ) 0 ^ 2 ≤ (y - κ) ^ 2 := by
        rcases max_cases (y - κ) 0 with h | h <;> rw [h.1]
        nlinarith [sq_nonneg (y - κ)]
      nlinarith [sq_nonneg (y + κ), sq_nonneg (y ^ 2 - 1)]
    · rw [integrable_map_measure (by fun_prop) (hZm j).aemeasurable]
      exact (hi4 j).add (integrable_const _)
    · rw [integral_map (hZm j).aemeasurable (by fun_prop),
        integral_add (hi4 j) (integrable_const _)]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have := hM b j _ le_rfl
      simp only [Z]; linarith
    have hbs : ∫ y, max (y - κ) 0 ∂bsLaw σ b = c := h.price σ b hσ (ha.trans hab)
    rw [hbs] at t1
    have t2 : Tendsto (fun j => K (max (stepCount σ ϖ (δ j) b * (ϖ * δ j ^ 2)) (σ ^ 2 * a / 2)))
        atTop (𝓝 κ) := by
      have hc := (h.hasDerivAt (σ ^ 2 * b) (mul_pos hσ2 hb')).continuousAt
      refine hc.tendsto.comp ?_
      have := (tendsto_stepCount_mul (σ := σ) h0 δ hδ hδ0 b).max
        (tendsto_const_nhds (x := σ ^ 2 * (a : ℝ) / 2))
      rwa [max_eq_left] at this
      have hab' : (a : ℝ) < b := hab
      nlinarith [mul_lt_mul_of_pos_left hab' hσ2, mul_pos hσ2 ha']
    have t3 := t1.add ((tendsto_const_nhds (x := κ)).sub t2).abs
    rw [sub_self, abs_zero, add_zero] at t3
    filter_upwards [t3.eventually (gt_mem_nhds (by linarith : c < c + ε / 2))] with j hj
    refine le_trans ?_ hj.le
    rw [integral_map (hZm j).aemeasurable (by fun_prop)]
    set k := K (max (stepCount σ ϖ (δ j) b * (ϖ * δ j ^ 2)) (σ ^ 2 * a / 2))
    have ip : Integrable (fun ω => max (Z j ω - κ) 0) (P j) :=
      (hw j).integrable (fun i _ _ => max (Real.exp (i * δ j) - κ) 0) _ 0 0
    have h4 := integral_mono
      ((hw j).integrable (fun i _ _ => max (Real.exp (i * δ j) - k) 0) (stepCount σ ϖ (δ j) b) 0 0)
      (ip.add (integrable_const |κ - k|)) fun ω => by
        simp only [Pi.add_apply, Z]
        refine max_le ?_ (by positivity)
        linarith [le_max_left (Real.exp (pos j (stepCount σ ϖ (δ j) b) ω * δ j) - κ) 0,
          le_abs_self (κ - k)]
    refine h4.trans ((integral_add ip (integrable_const _)).le.trans ?_)
    simp
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hfin
  have hshift : Tendsto (fun j => j + j₀) atTop atTop := tendsto_add_atTop_nat j₀
  have hmp : ∀ j, Measurable (walkPath σ ϖ (δ j) (pos j)) := fun j => measurable_walkPath (hw j)
  set S := Real.exp (7 * Real.exp 7 * (σ ^ 2 * b)) with hS
  refine ⟨256 * S * σ ^ 4 / ϖ ^ 2, fun j => ϖ * δ (j + j₀) ^ 2 / σ ^ 2,
    fun j => ⟨(P (j + j₀)).map (walkPath σ ϖ (δ (j + j₀)) (pos (j + j₀))),
      (Measure.isProbabilityMeasure_map_iff (hmp _).aemeasurable).2 inferInstance⟩,
    by positivity, ?_, fun d f => ?_, fun d => ⟨Real.exp (7 * Real.exp 7 * (σ ^ 2 * d.1)),
      fun j => ⟨?_, ?_⟩⟩, fun j => ?_, fun j => ?_, ?_⟩
  · simpa using (hη.comp hshift).div_const (σ ^ 2)
  · refine ((walk_tendsto_bsLaw h0 h1 δ hδ hδ0 hw σ d.1 _
      (tendsto_stepCount_mul h0 δ hδ hδ0 d.1) f).comp hshift).congr fun j => ?_
    change _ = ∫ x : Dyadic₀ → ℝ, f (x d) ∂(P (j + j₀)).map _
    exact (integral_map (f := fun x : Dyadic₀ → ℝ => f (x d)) (hmp _).aemeasurable
      (f.continuous.measurable.comp (measurable_pi_apply d)).aestronglyMeasurable).symm
  · change Integrable _ ((P (j + j₀)).map _)
    rw [integrable_map_measure ((measurable_pi_apply d).pow_const 4).aestronglyMeasurable
      (hmp _).aemeasurable]
    exact (hw _).integrable (fun i _ _ => Real.exp (i * δ (j + j₀)) ^ 4) _ 0 0
  · change ∫ x : Dyadic₀ → ℝ, x d ^ 4 ∂(P (j + j₀)).map _ ≤ _
    rw [integral_map (hmp _).aemeasurable
      ((measurable_pi_apply d).pow_const 4).aestronglyMeasurable]
    exact hM d.1 _ _ le_rfl
  · exact isMartingaleLaw_walkPath (hw _) h0
  · refine isExerciseBound_walkPath hσ h ha h0 (hδ _) (hw _) fun ρ hρ hρ0 hρ1 => ?_
    have h2 := hstar (j + j₀) (stepCount σ ϖ (δ (j + j₀)) a) ρ hρ hρ0 hρ1
    have h3 := herr (j + j₀)
    have h4 := hj₀ (j + j₀) (Nat.le_add_left _ _)
    exact h2.trans ((add_le_add h4 h3).trans (by linarith))
  · -- the increments
    have key : ∀ d e : Dyadic₀, e ≤ d → d.1 ≤ b → ∀ j,
        ∫ x, (x d - x e) ^ 4 ∂(P j).map (walkPath σ ϖ (δ j) (pos j)) ≤
          256 * S * σ ^ 4 / ϖ ^ 2 * (|(d.1 : ℝ) - e.1| + ϖ * δ j ^ 2 / σ ^ 2) ^ 2 := by
      intro d e hed hdb j
      have m1 := measurable_pi_apply (X := fun _ : Dyadic₀ => ℝ) d
      have m2 := measurable_pi_apply (X := fun _ : Dyadic₀ => ℝ) e
      rw [integral_map (hmp j).aemeasurable (by fun_prop)]
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (stepCount_mono (σ := σ) (δ := δ j) h0 hed)
      have h5 := (hw j).integral_increment_pow_four_le (hδ j) (hδ1 j) (S := S)
        (stepCount σ ϖ (δ j) e.1) i fun i' hi' => hM b j _ (by
          have := stepCount_mono (σ := σ) (δ := δ j) h0 hdb
          omega)
      rw [← hi] at h5
      refine h5.trans ?_
      have hde : (e.1 : ℝ) ≤ d.1 := hed
      have u1 := stepCount_mul_le (σ := σ) h0 (hδ j) d.1
      have u2 := lt_stepCount_mul (σ := σ) h0 (hδ j) e.1
      rw [hi] at u1
      push_cast at u1
      have hd0 := hδ j
      have u3 : i * (ϖ * δ j ^ 2) ≤ σ ^ 2 * (|(d.1 : ℝ) - e.1| + ϖ * δ j ^ 2 / σ ^ 2) := by
        rw [abs_of_nonneg (sub_nonneg.2 hde), mul_add, mul_div_cancel₀ _ hσ2.ne']
        nlinarith
      have u4 := pow_le_pow_left₀ (by positivity) u3 2
      have u5 : 256 * δ j ^ 4 * S * i ^ 2 = 256 * S / ϖ ^ 2 * (i * (ϖ * δ j ^ 2)) ^ 2 := by
        field_simp
      rw [u5]
      refine (mul_le_mul_of_nonneg_left u4 (by positivity)).trans (le_of_eq ?_)
      ring
    intro d e hd he j
    change ∫ x : Dyadic₀ → ℝ, (x d - x e) ^ 4 ∂(P (j + j₀)).map _ ≤ _
    rcases le_total e d with hde | hde
    · exact key d e hde hd _
    · have := key e d hde he (j + j₀)
      rw [abs_sub_comm] at this
      refine le_trans (le_of_eq ?_) this
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only; ring

end AmericanCallFullSurfaceMinimaxFactor
