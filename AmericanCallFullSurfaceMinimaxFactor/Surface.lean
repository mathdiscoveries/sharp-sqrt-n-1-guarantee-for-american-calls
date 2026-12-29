/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# The Black-Scholes surface

Basic facts about the laws `mu_s` and the European prices `bsCall`.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem measurable_bsMap (σ : ℝ) (s : ℝ≥0) :
    Measurable fun x : ℝ => Real.exp (σ * x - σ ^ 2 * s / 2) := by fun_prop

instance isProbabilityMeasure_bsLaw (σ : ℝ) (s : ℝ≥0) : IsProbabilityMeasure (bsLaw σ s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_bsMap σ s).aemeasurable).2 inferInstance

theorem integral_exp_gaussian' (a b : ℝ) (v : ℝ≥0) :
    Integrable (fun x => Real.exp (a * x + b)) (gaussianReal 0 v) ∧
    ∫ x, Real.exp (a * x + b) ∂gaussianReal 0 v = Real.exp (v * a ^ 2 / 2 + b) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) a
  simp only [mgf] at h
  simp_rw [Real.exp_add]
  refine ⟨(integrable_exp_mul_gaussianReal a).mul_const _, ?_⟩
  rw [integral_mul_const, h]
  simp

/-- Positivity of the price, which the bounds on `bsCall` below use. -/
theorem bsLaw_ae_pos (σ : ℝ) (s : ℝ≥0) : ∀ᵐ y ∂bsLaw σ s, 0 < y := by
  rw [bsLaw, ae_map_iff (measurable_bsMap σ s).aemeasurable measurableSet_Ioi]
  exact ae_of_all _ fun x => Real.exp_pos _

theorem integrable_id_bsLaw (σ : ℝ) (s : ℝ≥0) : Integrable (fun y : ℝ => y) (bsLaw σ s) := by
  rw [bsLaw, integrable_map_measure (by fun_prop) (measurable_bsMap σ s).aemeasurable]
  exact (integral_exp_gaussian' σ (-(σ ^ 2 * s / 2)) s).1

theorem integral_id_bsLaw (σ : ℝ) (s : ℝ≥0) : ∫ y, y ∂bsLaw σ s = 1 := by
  rw [bsLaw, integral_map (measurable_bsMap σ s).aemeasurable (by fun_prop)]
  refine (integral_exp_gaussian' σ (-(σ ^ 2 * s / 2)) s).2.trans ?_
  rw [show (s : ℝ) * σ ^ 2 / 2 + -(σ ^ 2 * s / 2) = 0 by ring, Real.exp_zero]

theorem integrable_sq_bsLaw (σ : ℝ) (s : ℝ≥0) : Integrable (fun y : ℝ => y ^ 2) (bsLaw σ s) := by
  rw [bsLaw, integrable_map_measure (by fun_prop) (measurable_bsMap σ s).aemeasurable]
  refine (integral_exp_gaussian' (2 * σ) (-(σ ^ 2 * s)) s).1.congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

theorem sqrt_bsLaw (σ : ℝ) (s : ℝ≥0) : Integrable (fun y : ℝ => √y) (bsLaw σ s) ∧
    ∫ y, √y ∂bsLaw σ s = Real.exp (-(σ ^ 2 * s / 8)) := by
  have he : ∀ x : ℝ, √(Real.exp (σ * x - σ ^ 2 * s / 2)) =
      Real.exp (σ / 2 * x + -(σ ^ 2 * s / 4)) := fun x => by
    rw [← Real.exp_half]; congr 1; ring
  have h := integral_exp_gaussian' (σ / 2) (-(σ ^ 2 * s / 4)) s
  constructor
  · rw [bsLaw, integrable_map_measure (by fun_prop) (measurable_bsMap σ s).aemeasurable]
    exact h.1.congr (ae_of_all _ fun x => (he x).symm)
  · rw [bsLaw, integral_map (measurable_bsMap σ s).aemeasurable (by fun_prop)]
    simp_rw [he]
    rw [h.2]; congr 1; ring

theorem integrable_payoff (σ : ℝ) (s : ℝ≥0) (x : ℝ) :
    Integrable (fun y => max (y - x) 0) (bsLaw σ s) :=
  ((integrable_id_bsLaw σ s).sub (integrable_const x)).pos_part

theorem bsCall_antitone (σ : ℝ) (s : ℝ≥0) : Antitone (bsCall σ s) := fun a b hab =>
  integral_mono (integrable_payoff σ s b) (integrable_payoff σ s a)
    fun y => max_le_max (by simp only; linarith) le_rfl

theorem bsCall_lipschitz (σ : ℝ) (s : ℝ≥0) : LipschitzWith 1 (bsCall σ s) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, bsCall, bsCall,
    ← integral_sub (integrable_payoff σ s a) (integrable_payoff σ s b), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := dist a b) (ae_of_all _ fun y => ?_)).trans
    (by simp)
  rw [Real.norm_eq_abs, Real.dist_eq]
  have := abs_max_sub_max_le_abs (y - a) (y - b) 0
  rwa [sub_sub_sub_cancel_left, abs_sub_comm b a] at this

theorem bsCall_of_nonpos (σ : ℝ) (s : ℝ≥0) {x : ℝ} (hx : x ≤ 0) : bsCall σ s x = 1 - x := by
  have : bsCall σ s x = ∫ y, (y - x) ∂bsLaw σ s := by
    refine integral_congr_ae ?_
    filter_upwards [bsLaw_ae_pos σ s] with y hy
    exact max_eq_left (by linarith)
  rw [this, integral_sub (integrable_id_bsLaw σ s) (integrable_const x), integral_id_bsLaw]
  simp

theorem one_sub_le_bsCall (σ : ℝ) (s : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    1 - √x * Real.exp (-(σ ^ 2 * s / 8)) ≤ bsCall σ s x := by
  obtain ⟨h1, h2⟩ := sqrt_bsLaw σ s
  rw [← h2, ← integral_const_mul, ← integral_id_bsLaw σ s,
    ← integral_sub (integrable_id_bsLaw σ s) (h1.const_mul _)]
  refine integral_mono_ae ((integrable_id_bsLaw σ s).sub (h1.const_mul _))
    (integrable_payoff σ s x) ?_
  filter_upwards [bsLaw_ae_pos σ s] with y hy
  have e1 := Real.sq_sqrt hx
  have e2 := Real.sq_sqrt hy.le
  have p1 := Real.sqrt_nonneg x
  have p2 := Real.sqrt_nonneg y
  rcases le_total (√x) (√y) with h | h
  · refine le_max_of_le_left ?_
    nlinarith
  · refine le_max_of_le_right ?_
    nlinarith

theorem bsCall_le_div (σ : ℝ) (s : ℝ≥0) {x : ℝ} (hx : 0 < x) :
    bsCall σ s x ≤ (∫ y, y ^ 2 ∂bsLaw σ s) / x := by
  rw [← integral_div]
  refine integral_mono (integrable_payoff σ s x) ((integrable_sq_bsLaw σ s).div_const x) fun y => ?_
  refine max_le ?_ (by positivity)
  rw [le_div_iff₀ hx]
  nlinarith [sq_nonneg (y - x), sq_nonneg y]

/-- Existence of the equal-price strike of Section 3. -/
theorem exists_strike (σ : ℝ) (s : ℝ≥0) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ x, 0 < x ∧ bsCall σ s x = c := by
  set A := ∫ y, y ^ 2 ∂bsLaw σ s
  have hA : 0 ≤ A := integral_nonneg fun y => sq_nonneg y
  have hx : 0 < A / c + 1 := by positivity
  have h1 : bsCall σ s (A / c + 1) ≤ c := by
    refine (bsCall_le_div σ s hx).trans ?_
    rw [div_le_iff₀ hx]
    have : c * (A / c + 1) = A + c := by field_simp
    linarith
  have h0 : bsCall σ s 0 = 1 := by simpa using bsCall_of_nonpos σ s le_rfl
  obtain ⟨x, hx1, hx2⟩ := intermediate_value_Icc' hx.le
    (bsCall_lipschitz σ s).continuous.continuousOn ⟨h1, h0.symm ▸ hc1.le⟩
  refine ⟨x, lt_of_le_of_ne hx1.1 ?_, hx2⟩
  rintro rfl
  rw [h0] at hx2
  exact hc1.ne' hx2

theorem bsCall_pos {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) (x : ℝ) : 0 < bsCall σ s x := by
  refine (integral_pos_iff_support_of_nonneg (f := fun y : ℝ => max (y - x) 0)
    (fun y => le_max_right _ _) (integrable_payoff σ s x)).2 ?_
  have hsupp : Set.Ioi x ⊆ Function.support fun y => max (y - x) 0 := fun y hy => by
    have : 0 < y - x := sub_pos.2 hy
    exact (lt_max_of_lt_left this).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsupp)
  rw [bsLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  have : NullSingletonClass (gaussianReal 0 s) := nullSingletonClass_gaussianReal hs.ne'
  have hac : volume ≪ gaussianReal 0 s := gaussianReal_absolutelyContinuous' 0 hs.ne'
  have hopen : IsOpen ((fun z : ℝ => Real.exp (σ * z - σ ^ 2 * s / 2)) ⁻¹' Set.Ioi x) :=
    isOpen_Ioi.preimage (by fun_prop)
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have hv := hac h0
  rw [hopen.measure_eq_zero_iff (μ := volume)] at hv
  have : (Real.log (|x| + 1) + σ ^ 2 * s / 2) / σ ∈
      (fun z : ℝ => Real.exp (σ * z - σ ^ 2 * s / 2)) ⁻¹' Set.Ioi x := by
    simp only [Set.mem_preimage, Set.mem_Ioi]
    rw [mul_div_cancel₀ _ hσ.ne', add_sub_cancel_right, Real.exp_log (by positivity)]
    linarith [le_abs_self x]
  rw [hv] at this
  exact this

end AmericanCallFullSurfaceMinimaxFactor
