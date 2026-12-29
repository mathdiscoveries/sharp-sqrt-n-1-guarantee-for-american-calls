/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction
public import AmericanCallFullSurfaceMinimaxFactor.Surface
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Dyadic times

Facts used to pass from a law of paths on the dyadic times to a model in continuous time: the dyadic
number just after a given time, the events up to a dyadic time, the dependence of the Black-Scholes law
on time, and a convergence lemma for integrals.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The first multiple of `2 ^ (-n)` that is strictly after `t`. -/
noncomputable def dyadicCeil (n : ℕ) (t : ℝ≥0) : Dyadic₀ :=
  ⟨((⌊2 ^ n * t⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ n, n, _, rfl⟩

theorem lt_dyadicCeil (n : ℕ) (t : ℝ≥0) : t < (dyadicCeil n t).1 := by
  simp only [dyadicCeil]
  rw [lt_div_iff₀ (by positivity), mul_comm]
  push_cast
  exact Nat.lt_floor_add_one _

theorem dyadicCeil_le (n : ℕ) (t : ℝ≥0) : (dyadicCeil n t).1 ≤ t + 1 / 2 ^ n := by
  simp only [dyadicCeil]
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h : (⌊2 ^ n * t⌋₊ : ℝ≥0) ≤ 2 ^ n * t := Nat.floor_le (by positivity)
  calc (⌊2 ^ n * t⌋₊ : ℝ≥0) + 1 ≤ 2 ^ n * t + 1 := by gcongr
    _ = (t + 1 / 2 ^ n) * 2 ^ n := by field_simp

theorem dyadicCeil_mono (n : ℕ) : Monotone (dyadicCeil n) := fun s t h => by
  rw [← Subtype.coe_le_coe]
  simp only [dyadicCeil]
  gcongr

theorem dyadicCeil_le_nat (n : ℕ) {t : ℝ≥0} {m : ℕ} (h : t < m) : (dyadicCeil n t).1 ≤ m := by
  simp only [dyadicCeil]
  rw [div_le_iff₀ (by positivity)]
  have : ⌊2 ^ n * t⌋₊ < m * 2 ^ n := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    rw [mul_comm]
    gcongr
  exact_mod_cast this

/-- The dyadic times just after `t` tend to `t` from the right. -/
theorem tendsto_dyadicCeil (t : ℝ≥0) :
    Tendsto (fun n => (dyadicCeil n t).1) atTop (𝓝[>] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => lt_dyadicCeil n t⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun n : ℕ => t + 1 / 2 ^ n)
    tendsto_const_nhds ?_ (fun n => (lt_dyadicCeil n t).le) fun n => dyadicCeil_le n t
  have h : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    push_cast
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa [one_div] using h.const_add t

/-! ## Events up to a dyadic time -/

theorem measurable_coord {d e : Dyadic₀} (h : e ≤ d) :
    Measurable[pathAlg d] fun x : Dyadic₀ → ℝ => x e :=
  Measurable.of_comap_le (le_iSup₂_of_le (f := fun (e : Dyadic₀) (_ : e ≤ d) =>
    MeasurableSpace.comap (fun x : Dyadic₀ → ℝ => x e) inferInstance) e h le_rfl)

theorem pathAlg_le (d : Dyadic₀) : pathAlg d ≤ (inferInstance : MeasurableSpace (Dyadic₀ → ℝ)) :=
  iSup₂_le fun e _ => (measurable_pi_apply e).comap_le

theorem pathAlg_mono {d e : Dyadic₀} (h : d ≤ e) : pathAlg d ≤ pathAlg e :=
  iSup₂_le fun _ hf => (measurable_coord (hf.trans h)).comap_le

/-! ## The Black-Scholes law as a function of time -/

/-- The law at time `s` as an image of the standard normal law. It makes the dependence on `s`
visible. -/
theorem integral_bsLaw_eq (σ : ℝ) (s : ℝ≥0) (f : BoundedContinuousFunction ℝ ℝ) :
    ∫ y, f y ∂bsLaw σ s =
      ∫ x, f (Real.exp (σ * (√(s : ℝ) * x) - σ ^ 2 * s / 2)) ∂gaussianReal 0 1 := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(s : ℝ))
  have hv : NNReal.mk (√(s : ℝ) ^ 2) (sq_nonneg _) * 1 = s := by ext; simp
  rw [mul_zero, hv] at h
  rw [bsLaw, integral_map (measurable_bsMap σ s).aemeasurable
    f.continuous.measurable.aestronglyMeasurable, ← h, integral_map (by fun_prop)]
  exact (f.continuous.measurable.comp (measurable_bsMap σ s)).aestronglyMeasurable

/-- The surface is weakly continuous in time. The model gets its law at a time that is not dyadic
from the laws at the dyadic times just after it. -/
theorem tendsto_integral_bsLaw (σ : ℝ) {s : ℕ → ℝ≥0} {t : ℝ≥0} (h : Tendsto s atTop (𝓝 t))
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n => ∫ y, f y ∂bsLaw σ (s n)) atTop (𝓝 (∫ y, f y ∂bsLaw σ t)) := by
  simp_rw [integral_bsLaw_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
    (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm _)
    (ae_of_all _ fun x => ?_)
  · exact (f.continuous.comp (by fun_prop)).aestronglyMeasurable
  · have hs : Tendsto (fun n => (s n : ℝ)) atTop (𝓝 t) := (NNReal.continuous_coe.tendsto t).comp h
    refine (f.continuous.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact (((hs.sqrt).mul_const x).const_mul σ).sub ((hs.const_mul (σ ^ 2)).div_const 2)

/-- The second moments grow continuously in time. So a martingale with these laws is
mean-square continuous, and its right limits at a dyadic time agree with its value there. -/
theorem integral_sq_bsLaw (σ : ℝ) (s : ℝ≥0) : ∫ y, y ^ 2 ∂bsLaw σ s = Real.exp (σ ^ 2 * s) := by
  rw [bsLaw, integral_map (measurable_bsMap σ s).aemeasurable (by fun_prop)]
  have h : ∀ x : ℝ, Real.exp (σ * x - σ ^ 2 * s / 2) ^ 2 =
      Real.exp (2 * σ * x + -(σ ^ 2 * s)) := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [h]
  rw [(integral_exp_gaussian' (2 * σ) (-(σ ^ 2 * s)) s).2]
  congr 1; ring

/-- The fourth moments are finite. The continuity argument and the products of two prices use this. -/
theorem integrable_pow_four_bsLaw (σ : ℝ) (s : ℝ≥0) :
    Integrable (fun y : ℝ => y ^ 4) (bsLaw σ s) := by
  rw [bsLaw, integrable_map_measure (by fun_prop) (measurable_bsMap σ s).aemeasurable]
  refine (integral_exp_gaussian' (4 * σ) (-(2 * σ ^ 2 * s)) s).1.congr (ae_of_all _ fun x => ?_)
  simp only [Function.comp, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-! ## A convergence lemma -/

/-- Nonnegative functions that converge almost everywhere, with convergent integrals, have convergent
integrals over every set. The martingale identities pass from dyadic times to all times by this. -/
theorem tendsto_setIntegral_of_nonneg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, Integrable (f n) P) (hg : Integrable g P)
    (hf0 : ∀ n, 0 ≤ᵐ[P] f n) (hg0 : 0 ≤ᵐ[P] g)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hint : Tendsto (fun n => ∫ ω, f n ω ∂P) atTop (𝓝 (∫ ω, g ω ∂P))) (A : Set Ω) :
    Tendsto (fun n => ∫ ω in A, f n ω ∂P) atTop (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hmin : Tendsto (fun n => ∫ ω, min (f n ω) (g ω) ∂P) atTop (𝓝 (∫ ω, g ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence g
      (fun n => ((hf n).inf hg).aestronglyMeasurable) hg (fun n => ?_) ?_
    · filter_upwards [hf0 n, hg0] with ω h1 h2
      rw [Real.norm_of_nonneg (le_min h1 h2)]
      exact min_le_right _ _
    · filter_upwards [hlim] with ω h
      simpa using h.min (tendsto_const_nhds (x := g ω))
  have habs : Tendsto (fun n => ∫ ω, |f n ω - g ω| ∂P) atTop (𝓝 0) := by
    have he : ∀ n, ∫ ω, |f n ω - g ω| ∂P =
        ∫ ω, f n ω ∂P + ∫ ω, g ω ∂P - 2 * ∫ ω, min (f n ω) (g ω) ∂P := fun n => by
      rw [← integral_const_mul, ← integral_add (hf n) hg]
      refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans
        (integral_sub (f := fun ω => f n ω + g ω) (g := fun ω => 2 * min (f n ω) (g ω))
          ((hf n).add hg) (((hf n).inf hg).const_mul 2))
      rcases le_total (f n ω) (g ω) with h | h
      · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right h]; ring
    simp_rw [he]
    have := (hint.add_const (∫ ω, g ω ∂P)).sub (hmin.const_mul 2)
    convert! this using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) habs
  rw [← integral_sub (hf n).integrableOn hg.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  exact setIntegral_le_integral ((hf n).sub hg).norm (ae_of_all _ fun ω => norm_nonneg _)

end AmericanCallFullSurfaceMinimaxFactor
