/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BrownianMotion
public import AmericanCallFullSurfaceMinimaxFactor.Surface
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# The Black-Scholes model

Geometric Brownian motion is a full-surface model with continuous paths.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

theorem integral_exp_gaussian (σ : ℝ) (v : ℝ≥0) :
    ∫ x, Real.exp (σ * x - σ ^ 2 * v / 2) ∂gaussianReal 0 v = 1 := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) σ
  simp only [mgf] at h
  simp_rw [sub_eq_add_neg, Real.exp_add]
  rw [integral_mul_const, h, ← Real.exp_add]
  rw [show 0 * σ + (v : ℝ) * σ ^ 2 / 2 + -(σ ^ 2 * v / 2) = 0 by ring, Real.exp_zero]

theorem integrable_exp_gaussian (σ : ℝ) (v : ℝ≥0) :
    Integrable (fun x => Real.exp (σ * x - σ ^ 2 * v / 2)) (gaussianReal 0 v) := by
  simp_rw [sub_eq_add_neg, Real.exp_add]
  exact (integrable_exp_mul_gaussianReal σ).mul_const _

section
universe u
variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

theorem hasLaw_blackScholesPrice (hB : IsPreBrownianReal W P) (σ : ℝ) (T : ℝ≥0) (s : Set.Iic T) :
    HasLaw (blackScholesPrice σ W T s) (bsLaw σ (s : ℝ≥0)) P :=
  HasLaw.comp (Y := fun x : ℝ => Real.exp (σ * x - σ ^ 2 * (s : ℝ≥0) / 2))
    ⟨(measurable_bsMap σ s).aemeasurable, rfl⟩ (hB.hasLaw_eval s)

/-- The price process of the Black-Scholes model is a martingale. -/
theorem martingale_blackScholesPrice (hW : ∀ s, StronglyMeasurable (W s))
    (hB : IsPreBrownianReal W P) (σ : ℝ) (T : ℝ≥0) :
    Martingale (blackScholesPrice σ W T) (brownianFiltration W hW T) P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have had : ∀ s : Set.Iic T, StronglyMeasurable[brownianFiltration W hW T s]
      (blackScholesPrice σ W T s) := by
    intro s
    have h1 : StronglyMeasurable[brownianFiltration W hW T s] (W (s : ℝ≥0)) :=
      Filtration.stronglyAdapted_natural (u := fun s : Set.Iic T => W (s : ℝ≥0))
        (fun s => hW (s : ℝ≥0)) s
    exact Real.continuous_exp.comp_stronglyMeasurable
      ((h1.const_mul σ).sub stronglyMeasurable_const)
  have hint : ∀ s : Set.Iic T, Integrable (blackScholesPrice σ W T s) P := fun s =>
    (hB.hasLaw_eval s).integrable_comp (integrable_exp_gaussian σ s)
  refine ⟨had, fun s t hst => ?_⟩
  have hst' : (s : ℝ≥0) ≤ t := hst
  set f : Ω → ℝ := fun ω => Real.exp (σ * (W t ω - W s ω) -
    σ ^ 2 * (((t : ℝ≥0) - (s : ℝ≥0) : ℝ≥0) : ℝ) / 2) with hf
  have hprod : blackScholesPrice σ W T t = blackScholesPrice σ W T s * f := by
    funext ω
    simp only [blackScholesPrice, hf, Pi.mul_apply, ← Real.exp_add, NNReal.coe_sub hst']
    congr 1
    ring
  have hlaw : HasLaw (fun ω => W t ω - W s ω) (gaussianReal 0 ((t : ℝ≥0) - (s : ℝ≥0))) P := by
    have h := (hB.shift (s : ℝ≥0)).hasLaw_eval ((t : ℝ≥0) - (s : ℝ≥0))
    simpa [add_tsub_cancel_of_le hst'] using h
  have hfint : Integrable f P :=
    hlaw.integrable_comp (integrable_exp_gaussian σ ((t : ℝ≥0) - (s : ℝ≥0)))
  have hfone : ∫ ω, f ω ∂P = 1 := by
    have h := hlaw.integral_comp (f := fun x => Real.exp (σ * x -
      σ ^ 2 * (((t : ℝ≥0) - (s : ℝ≥0) : ℝ≥0) : ℝ) / 2)) (by fun_prop)
    rw [integral_exp_gaussian] at h
    exact h
  rw [hprod]
  refine (condExp_mul_of_stronglyMeasurable_left (had s) (hprod ▸ hint t) hfint).trans ?_
  have hd : Measurable fun ω => W t ω - W s ω := ((hW t).sub (hW s)).measurable
  have hle : brownianFiltration W hW T s ≤
      MeasurableSpace.comap (fun ω (u : Set.Iic (s : ℝ≥0)) => W u ω) inferInstance := by
    refine iSup₂_le fun j hj => ?_
    rintro _ ⟨B, hBm, rfl⟩
    exact ⟨(fun x => x ⟨(j : ℝ≥0), hj⟩) ⁻¹' B, (measurable_pi_apply _) hBm, rfl⟩
  have hind : Indep (MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance)
      (brownianFiltration W hW T s) P := by
    have h := hB.indepFun_shift (s : ℝ≥0)
    have h2 : IndepFun (fun ω => W t ω - W s ω)
        (fun ω (u : Set.Iic (s : ℝ≥0)) => W u ω) P := by
      have := h.comp (φ := fun x : ℝ≥0 → ℝ => x ((t : ℝ≥0) - (s : ℝ≥0))) (ψ := id)
        (measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) _) measurable_id
      simpa [Function.comp_def, add_tsub_cancel_of_le hst'] using this
    exact indep_of_indep_of_le_right h2 hle
  have hfm : StronglyMeasurable[MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance] f := by
    have h1 : Measurable[MeasurableSpace.comap (fun ω => W t ω - W s ω) inferInstance]
        (fun ω => W t ω - W s ω) := comap_measurable _
    exact (Measurable.comp (g := fun x : ℝ => Real.exp (σ * x -
      σ ^ 2 * (((t : ℝ≥0) - (s : ℝ≥0) : ℝ≥0) : ℝ) / 2)) (by fun_prop) h1).stronglyMeasurable
  have hce := condExp_indep_eq hd.comap_le ((brownianFiltration W hW T).le s) hfm hind
  filter_upwards [hce] with ω hω
  rw [Pi.mul_apply, hω, hfone, mul_one]

/-- The full-surface model with price `exp (σ W_s - σ ^ 2 s / 2)`, in the filtration generated by a
pre-Brownian motion `W` with right-continuous paths. -/
noncomputable def gbmModel (σ : ℝ) (T : ℝ≥0) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ s, StronglyMeasurable (W s)) (hB : IsPreBrownianReal W P)
    (hr : ∀ ω s, ContinuousWithinAt (fun r => W r ω) (Set.Ici s) s) :
    FullSurfaceModel.{u} σ T where
  Ω := Ω
  mΩ := m
  P := P
  isProb := hB.isGaussianProcess.isProbabilityMeasure
  filtration := brownianFiltration W hW T
  price := blackScholesPrice σ W T
  martingale := martingale_blackScholesPrice hW hB σ T
  rightCts := fun ω s => by
    have h1 : ContinuousWithinAt (fun r : Set.Iic T => W (r : ℝ≥0) ω) (Set.Ici s) s :=
      ContinuousWithinAt.comp (t := Set.Ici (s : ℝ≥0)) (hr ω s)
        continuous_subtype_val.continuousWithinAt (fun r hr => hr)
    have h2 : ContinuousWithinAt (fun r : Set.Iic T => σ ^ 2 * (((r : ℝ≥0) : ℝ)) / 2)
        (Set.Ici s) s := by
      refine Continuous.continuousWithinAt ?_
      fun_prop
    exact Real.continuous_exp.continuousAt.comp_continuousWithinAt ((h1.const_mul σ).sub h2)
  law := hasLaw_blackScholesPrice hB σ T
end

attribute [instance] FullSurfaceModel.mΩ FullSurfaceModel.isProb

/-- The Black-Scholes model gives a member of the class `C`. -/
theorem classC_nonempty.{u} (σ : ℝ) (T : ℝ≥0) : (classC.{u} σ T).Nonempty := by
  obtain ⟨Ω, m, P, W, hW, hc, hB⟩ := exists_brownian.{u}
  refine ⟨gbmModel σ T P W hW hB.toIsPreBrownianReal
    fun ω s => (hc ω).continuousWithinAt, fun ω => ?_⟩
  change Continuous fun s : Set.Iic T => Real.exp (σ * W (s : ℝ≥0) ω - σ ^ 2 * ((s : ℝ≥0) : ℝ) / 2)
  have := hc ω
  fun_prop

end AmericanCallFullSurfaceMinimaxFactor
