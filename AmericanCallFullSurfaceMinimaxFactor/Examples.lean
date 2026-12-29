/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BlackScholes
public import AmericanCallFullSurfaceMinimaxFactor.Elementary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Examples used by the tests

Concrete dates, strikes, filtrations and models for `Sanity.lean`.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- Two dates, two strikes and a strike curve at which every European call costs `1 / 2`, for `σ = 1`.
It meets the hypotheses of the theorems about equal European prices. -/
theorem exists_equal_price_setup : ∃ (T : ℝ≥0) (t : Fin 2 → Set.Iic T) (k : Fin 2 → ℝ)
    (κ : Set.Iic T → ℝ), StrictMono t ∧ (t 0 : ℝ≥0) = 1 ∧ (t (Fin.last 1) : ℝ≥0) = T ∧
      IsAdmissible k ∧ (∀ i, bsCall 1 (t i : ℝ≥0) (k i) = 1 / 2) ∧
      ∀ s : Set.Iic T, bsCall 1 (s : ℝ≥0) (κ s) = 1 / 2 := by
  have hch : ∀ s : ℝ≥0, ∃ x, 0 < x ∧ bsCall 1 s x = 1 / 2 := fun s =>
    exists_strike 1 s (by norm_num) (by norm_num)
  choose q hq0 hq using hch
  have hlim : Tendsto (fun s : ℝ≥0 => 1 - √(q 1) * Real.exp (-(1 ^ 2 * s / 8))) atTop
      (𝓝 (1 - √(q 1) * 0)) := by
    refine tendsto_const_nhds.sub (Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_))
    have : Tendsto (fun s : ℝ≥0 => (s : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
    simpa using this.atTop_div_const (by norm_num : (0 : ℝ) < 8)
  rw [mul_zero, sub_zero] at hlim
  obtain ⟨T, hT, hT1⟩ := ((hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_gt_atTop 1)).exists
  have hlt : q 1 < q T := by
    by_contra hcon
    have h1 := bsCall_antitone 1 T (not_lt.1 hcon)
    have h2 := one_sub_le_bsCall 1 T (hq0 1).le
    rw [hq T] at h1
    linarith
  refine ⟨T, ![⟨1, hT1.le⟩, ⟨T, le_rfl⟩], ![q 1, q T], fun s => q s, ?_, rfl, rfl, ⟨hq0 1, ?_⟩, ?_,
    fun s => hq s⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hT1
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact hq 1
    · exact hq T

/-- The dates `0` and `1`. -/
def toyDates : Fin 2 → Set.Iic (1 : ℝ≥0) := ![⟨0, zero_le_one⟩, ⟨1, le_rfl⟩]

/-- The filtration on a two-point space that never learns anything. -/
def blindFiltration : Filtration (Set.Iic (1 : ℝ≥0)) (⊤ : MeasurableSpace Bool) where
  seq _ := ⊥
  mono' _ _ _ := le_rfl
  le' _ := bot_le

/-- A process on a two-point space that is `0` before time `1` and then shows the point. -/
noncomputable def toyProcess (s : ℝ≥0) (b : Bool) : ℝ := if b = true ∧ 1 ≤ s then 1 else 0

theorem toyProcess_stronglyMeasurable (s : ℝ≥0) :
    @StronglyMeasurable Bool ℝ _ ⊤ (toyProcess s) := by
  let _ : MeasurableSpace Bool := ⊤
  exact (measurable_from_top (f := toyProcess s)).stronglyMeasurable

/-- Geometric Brownian motion, changed on a null set of paths to a price that jumps at time `1`. -/
theorem exists_model_not_continuous :
    ∃ M : FullSurfaceModel.{0} 1 1, M ∉ classC.{0} 1 1 := by
  obtain ⟨Ω, m, P, W, hW, hc, hB⟩ := exists_brownian.{0}
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let P' : Measure (Ω × Bool) := P.prod (Measure.dirac true)
  let W' : ℝ≥0 → Ω × Bool → ℝ := fun s p => if p.2 = true then W s p.1 else if 1 ≤ s then 1 else 0
  have hW' : ∀ s, StronglyMeasurable (W' s) := fun s =>
    StronglyMeasurable.ite (measurable_snd (measurableSet_singleton true))
      ((hW s).comp_measurable measurable_fst) stronglyMeasurable_const
  have h1 : IsPreBrownianReal (fun s (p : Ω × Bool) => W s p.1) P' :=
    ⟨fun I => (hB.hasLaw I).comp (measurePreserving_fst (μ := P) (ν := Measure.dirac true)).hasLaw⟩
  have hae : ∀ᵐ p ∂P', p.2 = true := by
    have h2 : ∀ᵐ b ∂Measure.dirac true, b = true := by simp
    exact (measurePreserving_snd (μ := P)
      (ν := Measure.dirac true)).quasiMeasurePreserving.ae h2
  have hB' : IsPreBrownianReal W' P' := h1.congr fun s => by
    filter_upwards [hae] with p hp
    simp [W', hp]
  have hr : ∀ p s, ContinuousWithinAt (fun r => W' r p) (Set.Ici s) s := by
    rintro ⟨ω, b⟩ s
    cases b
    · by_cases hs : 1 ≤ s
      · refine (continuousWithinAt_const (b := (1 : ℝ))).congr (fun r hr => ?_) ?_
        · simp [W', le_trans hs hr]
        · simp [W', hs]
      · have hev : (fun r => W' r (ω, false)) =ᶠ[𝓝[Set.Ici s] s] fun _ => (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (not_le.1 hs))] with r hr
          simp [W', not_le.2 hr]
        exact (continuousWithinAt_const).congr_of_eventuallyEq hev (by simp [W', hs])
    · simpa [W'] using (hc ω).continuousWithinAt
  have hne : Nonempty Ω := P.nonempty_of_neZero
  refine ⟨gbmModel 1 1 P' W' hW' hB' hr, fun hcon => ?_⟩
  have hcont : Continuous fun s : Set.Iic (1 : ℝ≥0) =>
      Real.exp (1 * W' (s : ℝ≥0) (hne.some, false) - 1 ^ 2 * ((s : ℝ≥0) : ℝ) / 2) :=
    hcon (hne.some, false)
  have hg : Continuous fun s : Set.Iic (1 : ℝ≥0) => W' (s : ℝ≥0) (hne.some, false) := by
    have h3 := (hcont.log fun s => (Real.exp_pos _).ne').add
      (show Continuous fun s : Set.Iic (1 : ℝ≥0) => ((s : ℝ≥0) : ℝ) / 2 by fun_prop)
    refine h3.congr fun s => ?_
    simp only [Pi.add_apply, Real.log_exp]; ring
  have : PreconnectedSpace (Set.Iic (1 : ℝ≥0)) := Subtype.preconnectedSpace isPreconnected_Iic
  have hmem := intermediate_value_univ (⟨0, zero_le_one⟩ : Set.Iic (1 : ℝ≥0)) ⟨1, le_rfl⟩ hg
  obtain ⟨s, hs⟩ := hmem (show (1 / 2 : ℝ) ∈ _ by simp [W']; norm_num)
  simp only [W', Bool.false_eq_true, ite_false] at hs
  split_ifs at hs <;> norm_num at hs

end AmericanCallFullSurfaceMinimaxFactor
