/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.RightExercise

/-!
# The model with continuous paths

Let `0 < a ≤ T < b`, where `b` is a natural number, and let `κ` be a strike curve that is continuous
on `(0, ∞)`. A martingale law `Q` of dyadic paths with the Black-Scholes laws as marginals has a
continuous version if, up to time `b`, the fourth moments of its increments are at most a constant
times the square of the time step. The version is a full-surface model on `[0, T]` in the class `C`.
If `D` is an exercise bound of `Q` for `κ` on `[a, b]`, then every stopping time with values in
`[a, T]` is worth at most `D` in this model (`exists_continuous_model`).
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

/-- The space of dyadic paths, moved to the universe of the model. -/
theorem measurePreserving_down (Q : Measure (Dyadic₀ → ℝ)) :
    MeasurePreserving (ULift.down : ULift.{u} (Dyadic₀ → ℝ) → Dyadic₀ → ℝ) (Q.map ULift.up) Q :=
  ⟨measurable_down, by rw [Measure.map_map measurable_down measurable_up]; exact Measure.map_id⟩

/-- A process with right-continuous paths that agrees almost surely with the given dyadic path at each
dyadic time up to `b` is a right-continuous version: change the dyadic path on a null event. -/
theorem exists_rightVersion {Q : Measure (Dyadic₀ → ℝ)} {b : ℝ≥0}
    {W : ℝ≥0 → ULift.{u} (Dyadic₀ → ℝ) → ℝ} (hWm : ∀ s, Measurable (W s))
    (hr : ∀ ω t, Tendsto (fun s => W s ω) (𝓝[>] t) (𝓝 (W t ω)))
    (hae : ∀ d : Dyadic₀, d.1 ≤ b → (fun ω => ω.down d) =ᵐ[Q.map ULift.up] W d.1) :
    ∃ Φ : ULift.{u} (Dyadic₀ → ℝ) → Dyadic₀ → ℝ, IsRightVersion (Q.map ULift.up) Q b W Φ := by
  classical
  let Φ : ULift.{u} (Dyadic₀ → ℝ) → Dyadic₀ → ℝ := fun ω d =>
    if d.1 ≤ b then W d.1 ω else ω.down d
  have hΦm : Measurable Φ := Measurable.of_eval fun d => by
    by_cases hd : d.1 ≤ b
    · simp only [Φ, hd, ite_true]
      exact hWm d.1
    · simp only [Φ, hd, ite_false]
      exact (measurable_pi_apply d).comp measurable_down
  have hΦ : (ULift.down : ULift.{u} (Dyadic₀ → ℝ) → Dyadic₀ → ℝ) =ᵐ[Q.map ULift.up] Φ := by
    have : ∀ᵐ ω ∂Q.map ULift.up, ∀ d : Dyadic₀, d.1 ≤ b → ω.down d = W d.1 ω :=
      ae_all_iff.2 fun d => by
        by_cases hd : d.1 ≤ b
        · exact (hae d hd).mono fun ω hω _ => hω
        · exact ae_of_all _ fun ω h => absurd h hd
    filter_upwards [this] with ω hω
    funext d
    by_cases hd : d.1 ≤ b
    · simp only [Φ, hd, ite_true, hω d hd]
    · simp only [Φ, hd, ite_false]
  refine ⟨Φ, ⟨hΦm, ?_⟩, hr, fun d hd ω => ?_⟩
  · rw [← Measure.map_congr hΦ, (measurePreserving_down Q).map_eq]
  · simp only [Φ, hd, ite_true]

/-- **Existence of the model with continuous paths.** -/
theorem exists_continuous_model {σ : ℝ} {T b : ℝ≥0} (hb : ∃ m : ℕ, b = m) (hTb : T < b)
    {κ : ℝ≥0 → ℝ} {a : ℝ≥0} (ha : 0 < a) (haT : a ≤ T) (hκ : ContinuousOn κ (Set.Ioi 0))
    (Q : ProbabilityMeasure (Dyadic₀ → ℝ))
    (hlaw : ∀ d : Dyadic₀, (Q : Measure (Dyadic₀ → ℝ)).map (fun x => x d) = bsLaw σ d.1)
    (hmart : IsMartingaleLaw (Q : Measure (Dyadic₀ → ℝ))) {D : ℝ}
    (hstar : IsExerciseBound κ a b D (Q : Measure (Dyadic₀ → ℝ))) {C : ℝ}
    (hinc : ∀ d e : Dyadic₀, d.1 ≤ b → e.1 ≤ b →
      ∫ x, (x d - x e) ^ 4 ∂(Q : Measure (Dyadic₀ → ℝ)) ≤ C * |(d.1 : ℝ) - e.1| ^ 2) :
    ∃ M ∈ classC.{u} σ T, ∀ τ : M.Ω → Set.Iic T,
      IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
      (∀ ω, a ≤ (τ ω : ℝ≥0)) →
      Integrable (fun ω => max (M.price (τ ω) ω - κ (τ ω)) 0) M.P ∧
        ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P ≤ D := by
  classical
  obtain ⟨B, rfl⟩ := hb
  set Q₀ : Measure (Dyadic₀ → ℝ) := (Q : Measure (Dyadic₀ → ℝ))
  let P : Measure (ULift.{u} (Dyadic₀ → ℝ)) := Q₀.map ULift.up
  have hP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).2 inferInstance
  have hdown := measurePreserving_down.{u} Q₀
  let e : Dyadic₀ := ⟨B, 0, B, by simp⟩
  let S₀ : Set ℝ≥0 := {d | ∃ m j : ℕ, d = (j : ℝ≥0) / 2 ^ m}
  let X : ℝ≥0 → ULift.{u} (Dyadic₀ → ℝ) → ℝ := fun s ω =>
    if h : s ∈ S₀ then ω.down (min ⟨s, h⟩ e) else 0
  have hXm : ∀ s, StronglyMeasurable (X s) := fun s => by
    by_cases h : s ∈ S₀
    · simp only [X, h, dite_eq_left]
      exact ((measurable_pi_apply _).comp measurable_down).stronglyMeasurable
    · simp only [X, h, dite_eq_right, not_false_eq_true]
      exact stronglyMeasurable_const
  have h4 : ∀ d : Dyadic₀, Integrable (fun x : Dyadic₀ → ℝ => x d ^ 4) Q₀ := fun d => by
    have := integrable_pow_four_bsLaw σ d.1
    rw [← hlaw d] at this
    exact (integrable_map_measure (f := fun x : Dyadic₀ → ℝ => x d) (g := fun y : ℝ => y ^ 4)
      (by fun_prop) (measurable_pi_apply d).aemeasurable).1 this
  have h4' : ∀ d f : Dyadic₀, Integrable (fun x : Dyadic₀ → ℝ => (x d - x f) ^ 4) Q₀ := fun d f => by
    refine Integrable.mono' (((h4 d).add (h4 f)).const_mul 8)
      (((measurable_pi_apply d).sub (measurable_pi_apply f)).pow_const 4).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (x d + x f), sq_nonneg (x d - x f), sq_nonneg (x d ^ 2 - x f ^ 2),
      sq_nonneg ((x d + x f) ^ 2 - (x d - x f) ^ 2), sq_nonneg ((x d + x f) ^ 2),
      mul_nonneg (sq_nonneg (x d + x f)) (sq_nonneg (x d - x f))]
  have htail : ∀ s ∈ S₀, ∀ t ∈ S₀, ∀ r : ℝ, 0 < r → P {ω | r < |X s ω - X t ω|} ≤
      ENNReal.ofReal (max C 0 * (nndist (s : ℝ) t : ℝ) ^ 2 / r ^ 4) := by
    intro s hs t ht r hr
    set d : Dyadic₀ := min ⟨s, hs⟩ e with hd
    set f : Dyadic₀ := min ⟨t, ht⟩ e with hf
    have hset : {ω | r < |X s ω - X t ω|} =
        (ULift.down : ULift.{u} (Dyadic₀ → ℝ) → _) ⁻¹' {x | r < |x d - x f|} := by
      ext ω; simp only [X, hs, ht, dite_eq_left, Set.mem_ofPred_eq, Set.mem_preimage, d, f]
    have hms : MeasurableSet {x : Dyadic₀ → ℝ | r < |x d - x f|} :=
      (measurable_norm.comp ((measurable_pi_apply d).sub (measurable_pi_apply f))) measurableSet_Ioi
    rw [hset, hdown.measure_preimage hms.nullMeasurableSet, ← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hM := mul_meas_ge_le_integral_of_nonneg (μ := Q₀)
      (f := fun x : Dyadic₀ → ℝ => (x d - x f) ^ 4) (ae_of_all _ fun x => by positivity)
      (h4' d f) (r ^ 4)
    have hsub : Q₀.real {x | r < |x d - x f|} ≤ Q₀.real {x | r ^ 4 ≤ (x d - x f) ^ 4} :=
      measureReal_mono fun x hx => by
        have : r ^ 4 ≤ |x d - x f| ^ 4 := pow_le_pow_left₀ hr.le (le_of_lt hx) 4
        simpa [Even.pow_abs (show Even 4 by decide)] using this
    have hdist : |(d.1 : ℝ) - f.1| ≤ (nndist (s : ℝ) t : ℝ) := by
      rw [coe_nndist, Real.dist_eq]
      have h1 : (d.1 : ℝ) = min (s : ℝ) B := by
        rcases le_total (⟨s, hs⟩ : Dyadic₀) e with h | h
        · rw [hd, min_eq_left h]
          exact (min_eq_left (by exact_mod_cast (show s ≤ B from h))).symm
        · rw [hd, min_eq_right h]
          exact (min_eq_right (by exact_mod_cast (show (B : ℝ≥0) ≤ s from h))).symm
      have h2 : (f.1 : ℝ) = min (t : ℝ) B := by
        rcases le_total (⟨t, ht⟩ : Dyadic₀) e with h | h
        · rw [hf, min_eq_left h]
          exact (min_eq_left (by exact_mod_cast (show t ≤ B from h))).symm
        · rw [hf, min_eq_right h]
          exact (min_eq_right (by exact_mod_cast (show (B : ℝ≥0) ≤ t from h))).symm
      rw [h1, h2]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      simp
    have hfin := hinc d f (Subtype.coe_le_coe.2 (min_le_right _ _))
      (Subtype.coe_le_coe.2 (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)]
    calc Q₀.real {x | r < |x d - x f|} * r ^ 4 ≤ r ^ 4 * Q₀.real {x | r ^ 4 ≤ (x d - x f) ^ 4} := by
          rw [mul_comm]; gcongr
      _ ≤ C * |(d.1 : ℝ) - f.1| ^ 2 := hM.trans hfin
      _ ≤ max C 0 * |(d.1 : ℝ) - f.1| ^ 2 := by gcongr; exact le_max_left _ _
      _ ≤ max C 0 * (nndist (s : ℝ) t : ℝ) ^ 2 := by gcongr
  obtain ⟨W, hWm, hWc, hXW⟩ := exists_continuous_modification_on P X hXm S₀
    (fun n j => ⟨n, j, rfl⟩) (le_max_right C 0) htail
  obtain ⟨Φ, hΦ⟩ := exists_rightVersion (Q := Q₀) (b := B) (W := W) (fun s => (hWm s).measurable)
    (fun ω t => ((hWc ω).tendsto t).mono_left nhdsWithin_le_nhds) fun d hd => by
      refine EventuallyEq.trans (ae_of_all _ fun ω => ?_) (hXW d.1 d.2)
      have h : d.1 ∈ S₀ := d.2
      simp only [X, h, dite_eq_left]
      rw [min_eq_left (show (⟨d.1, h⟩ : Dyadic₀) ≤ e from hd)]
  refine ⟨rightModel hΦ hlaw hmart hTb, fun ω => (hWc ω).comp continuous_subtype_val,
    fun τ hτ hτa => ?_⟩
  exact exercise_le_of_rightVersion hΦ hlaw hstar hκ ha hTb haT hτ hτa

end AmericanCallFullSurfaceMinimaxFactor
