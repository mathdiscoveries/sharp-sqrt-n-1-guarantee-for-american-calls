/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BlackScholes
public import AmericanCallFullSurfaceMinimaxFactor.DyadicTimes

/-!
# From a law of dyadic paths to a full-surface model

Let `Q` be a martingale law of paths on the dyadic times with the Black-Scholes laws as marginals.
Suppose that a process `W` with right-continuous paths agrees, at the dyadic times up to a whole number
`b`, with a random dyadic path of law `Q`. Then `W` is a full-surface model on `[0, T]` for each `T < b`,
for the filtration that it generates (`rightModel`).

For each time `s` before a dyadic time `d ≤ b`, what `W` shows up to `s` is determined by the dyadic path
up to `d` (`IsRightVersion.natural_le`). `RightExercise.lean` uses this for stopping times.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

/-- The process `W` is a right-continuous version, up to the time `b`, of a random dyadic path `Φ` of
law `Q`. -/
structure IsRightVersion {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω)
    (Q : Measure (Dyadic₀ → ℝ)) (b : ℝ≥0) (W : ℝ≥0 → Ω → ℝ) (Φ : Ω → Dyadic₀ → ℝ) : Prop where
  measurePreserving : MeasurePreserving Φ P Q
  rightCts : ∀ ω t, Tendsto (fun s => W s ω) (𝓝[>] t) (𝓝 (W t ω))
  eq_dyadic : ∀ d : Dyadic₀, d.1 ≤ b → ∀ ω, W d.1 ω = Φ ω d

section

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {Q : Measure (Dyadic₀ → ℝ)} {b : ℝ≥0}
  {W : ℝ≥0 → Ω → ℝ} {Φ : Ω → Dyadic₀ → ℝ}

theorem IsRightVersion.tendsto_ceil (h : IsRightVersion P Q b W Φ) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun n => W (dyadicCeil n t).1 ω) atTop (𝓝 (W t ω)) :=
  (h.rightCts ω t).comp (tendsto_dyadicCeil t)

theorem comap_pathAlg_le (h : IsRightVersion P Q b W Φ) (d : Dyadic₀) :
    (pathAlg d).comap Φ ≤ m :=
  (MeasurableSpace.comap_mono (pathAlg_le d)).trans h.measurePreserving.measurable.comap_le

/-- The value at `t` is a limit of values at dyadic times in `(t, d]`. -/
theorem IsRightVersion.measurable_of_lt (h : IsRightVersion P Q b W Φ) {t : ℝ≥0} {d : Dyadic₀}
    (htd : t < d.1) (hdb : d.1 ≤ b) : Measurable[(pathAlg d).comap Φ] (W t) := by
  have hev : ∀ᶠ n in atTop, (dyadicCeil n t).1 ≤ d.1 :=
    ((tendsto_dyadicCeil t).mono_right nhdsWithin_le_nhds).eventually_le_const htd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine @measurable_of_tendsto_metrizable Ω ℝ ((pathAlg d).comap Φ) _ _ _ _
    (fun n ω => W (dyadicCeil (n + N) t).1 ω) _ (fun n => ?_) ?_
  · have hle := hN (n + N) (by omega)
    have he : (fun ω => W (dyadicCeil (n + N) t).1 ω) =
        (fun x : Dyadic₀ → ℝ => x (dyadicCeil (n + N) t)) ∘ Φ :=
      funext fun ω => h.eq_dyadic _ (hle.trans hdb) ω
    rw [he]
    exact (measurable_coord hle).comp (comap_measurable Φ)
  · exact tendsto_pi_nhds.2 fun ω => (tendsto_add_atTop_iff_nat N).2 (h.tendsto_ceil ω t)

theorem IsRightVersion.hasLaw_dyadic {σ : ℝ} (h : IsRightVersion P Q b W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) {d : Dyadic₀} (hdb : d.1 ≤ b) :
    HasLaw (W d.1) (bsLaw σ d.1) P := by
  have he : W d.1 = (fun x : Dyadic₀ → ℝ => x d) ∘ Φ := funext fun ω => h.eq_dyadic d hdb ω
  have hm := h.measurePreserving.measurable
  refine ⟨?_, ?_⟩
  · rw [he]; exact ((measurable_pi_apply d).comp hm).aemeasurable
  · rw [he, ← Measure.map_map (measurable_pi_apply d) hm, h.measurePreserving.map_eq, hlaw]

variable {B : ℕ}

/-- The law at a time that is not dyadic is the weak limit of the laws at the dyadic times after it. -/
theorem IsRightVersion.hasLaw {σ : ℝ} [IsProbabilityMeasure P] (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) {t : ℝ≥0} (ht : t < B) :
    HasLaw (W t) (bsLaw σ t) P := by
  have hd := fun n => dyadicCeil_le_nat n ht
  have hm : Measurable (W t) :=
    (h.measurable_of_lt (lt_dyadicCeil 0 t) (hd 0)).mono (comap_pathAlg_le h _) le_rfl
  refine ⟨hm.aemeasurable, ?_⟩
  have : IsProbabilityMeasure (P.map (W t)) := 
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  refine tendsto_nhds_unique (f := fun n => ∫ ω, f (W (dyadicCeil n t).1 ω) ∂P) (l := atTop) ?_ ?_
  · refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun x => f.norm_coe_le_norm _)
      (ae_of_all _ fun ω => (f.continuous.tendsto _).comp (h.tendsto_ceil ω t))
    exact f.continuous.measurable.comp_aemeasurable
      (h.hasLaw_dyadic hlaw (hd n)).aemeasurable |>.aestronglyMeasurable
  · have := tendsto_integral_bsLaw σ
      ((tendsto_dyadicCeil t).mono_right nhdsWithin_le_nhds) f
    refine this.congr fun n => ?_
    rw [← (h.hasLaw_dyadic hlaw (hd n)).map_eq,
      integral_map (h.hasLaw_dyadic hlaw (hd n)).aemeasurable
        f.continuous.measurable.aestronglyMeasurable]

theorem IsRightVersion.stronglyMeasurable (h : IsRightVersion P Q B W Φ) {T : ℝ≥0} (hT : T < B)
    (s : Set.Iic T) : StronglyMeasurable (W (s : ℝ≥0)) :=
  ((h.measurable_of_lt (lt_dyadicCeil 0 _) (dyadicCeil_le_nat 0 (lt_of_le_of_lt s.2 hT))).mono
    (comap_pathAlg_le h _) le_rfl).stronglyMeasurable

/-- What the process shows up to time `s` is determined by the dyadic path up to any later dyadic
time. -/
theorem IsRightVersion.natural_le (h : IsRightVersion P Q B W Φ) {T : ℝ≥0} (hT : T < B)
    (s : Set.Iic T) {d : Dyadic₀} (hsd : (s : ℝ≥0) < d.1) (hd : d.1 ≤ B) :
    Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0)) (h.stronglyMeasurable hT) s ≤
      (pathAlg d).comap Φ := by
  refine iSup₂_le fun r hr => ?_
  have := (h.measurable_of_lt (lt_of_le_of_lt (show (r : ℝ≥0) ≤ s from hr) hsd) hd).comap_le
  rwa [BorelSpace.measurable_eq (α := ℝ)] at this

/-- Set integrals of the dyadic martingale, on events of the sample space. -/
theorem IsRightVersion.setIntegral_eq (h : IsRightVersion P Q b W Φ) (hmart : IsMartingaleLaw Q)
    {d e : Dyadic₀} (hde : d ≤ e) (heb : e.1 ≤ b) {A : Set Ω}
    (hA : MeasurableSet[(pathAlg d).comap Φ] A) :
    ∫ ω in A, W e.1 ω ∂P = ∫ ω in A, W d.1 ω ∂P := by
  obtain ⟨A', hA', rfl⟩ := hA
  have hΦ := h.measurePreserving
  have hA'' : MeasurableSet A' := pathAlg_le d _ hA'
  have key := hmart.2 d e hde (A'.indicator fun _ => 1) (measurable_const.indicator hA')
    fun x => by by_cases hx : x ∈ A' <;> simp [hx]
  have hset : ∀ f : Dyadic₀, f.1 ≤ b →
      ∫ ω in Φ ⁻¹' A', W f.1 ω ∂P = ∫ x in A', x f ∂Q := fun f hf => by
    rw [← hΦ.map_eq, setIntegral_map hA'' (measurable_pi_apply f).aestronglyMeasurable
      hΦ.measurable.aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun ω => h.eq_dyadic f hf ω)
  rw [hset e heb, hset d (le_trans hde heb), ← sub_eq_zero,
    ← integral_sub (hmart.1 e).integrableOn (hmart.1 d).integrableOn, ← integral_indicator hA'',
    ← key]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A' <;> simp [hx]

theorem IsRightVersion.martingale {σ : ℝ} [IsProbabilityMeasure P] (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hmart : IsMartingaleLaw Q)
    {T : ℝ≥0} (hT : T < B) :
    Martingale (fun s : Set.Iic T => W (s : ℝ≥0))
      (Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0)) (h.stronglyMeasurable hT)) P := by
  have hsm := h.stronglyMeasurable hT
  have hB : ∀ s : Set.Iic T, (s : ℝ≥0) < B := fun s => lt_of_le_of_lt s.2 hT
  have hint : ∀ {t : ℝ≥0}, HasLaw (W t) (bsLaw σ t) P → Integrable (W t) P := fun hl =>
    hl.integrable_comp (integrable_id_bsLaw σ _)
  have hone : ∀ {t : ℝ≥0}, HasLaw (W t) (bsLaw σ t) P → ∫ ω, W t ω ∂P = 1 := fun hl =>
    (hl.integral_comp (f := fun y : ℝ => y) (by fun_prop)).trans (integral_id_bsLaw σ _)
  have hnn : ∀ {t : ℝ≥0}, HasLaw (W t) (bsLaw σ t) P → 0 ≤ᵐ[P] W t := fun {t} hl => by
    have := bsLaw_ae_pos σ t
    rw [← hl.map_eq] at this
    exact (ae_of_ae_map hl.aemeasurable this).mono fun ω hω => le_of_lt hω
  have hl := fun s : Set.Iic T => h.hasLaw hlaw (hB s)
  have hln := fun (n : ℕ) (s : Set.Iic T) => h.hasLaw_dyadic hlaw (dyadicCeil_le_nat n (hB s))
  have hset : ∀ (s : Set.Iic T) (A : Set Ω), Tendsto
      (fun n => ∫ ω in A, W (dyadicCeil n (s : ℝ≥0)).1 ω ∂P) atTop
      (𝓝 (∫ ω in A, W (s : ℝ≥0) ω ∂P)) := fun s A => by
    refine tendsto_setIntegral_of_nonneg (fun n => hint (hln n s)) (hint (hl s))
      (fun n => hnn (hln n s)) (hnn (hl s)) (ae_of_all _ fun ω => h.tendsto_ceil ω _) ?_ A
    simp_rw [hone (hl s), fun n => hone (hln n s)]
    exact tendsto_const_nhds
  refine ⟨Filtration.stronglyAdapted_natural hsm, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ s) (hint (hl t))
    (fun A _ _ => (hint (hl s)).integrableOn) (fun A hA _ => ?_)
    (Filtration.stronglyAdapted_natural hsm s).aestronglyMeasurable).symm
  refine tendsto_nhds_unique (hset s A) ((hset t A).congr fun n => ?_)
  exact h.setIntegral_eq hmart (dyadicCeil_mono n hst) (dyadicCeil_le_nat n (hB t))
    (h.natural_le hT s (lt_dyadicCeil n _) (dyadicCeil_le_nat n (hB s)) A hA)

/-- The full-surface model given by a right-continuous version, with the filtration that it
generates on `[0, T]`. -/
noncomputable def rightModel {σ : ℝ} [hP : IsProbabilityMeasure P] (h : IsRightVersion P Q B W Φ)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (hmart : IsMartingaleLaw Q)
    {T : ℝ≥0} (hT : T < B) : FullSurfaceModel.{u} σ T where
  Ω := Ω
  mΩ := m
  P := P
  isProb := hP
  filtration := Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0)) (h.stronglyMeasurable hT)
  price := fun s => W (s : ℝ≥0)
  martingale := h.martingale hlaw hmart hT
  rightCts := fun ω s => by
    have h1 : ContinuousWithinAt (fun r => W r ω) (Set.Ioi (s : ℝ≥0)) (s : ℝ≥0) := h.rightCts ω s
    have h2 := continuousWithinAt_Ioi_iff_Ici.1 h1
    exact h2.comp (f := fun r : Set.Iic T => (r : ℝ≥0)) continuous_subtype_val.continuousWithinAt
      fun r hr => hr
  law := fun s => h.hasLaw hlaw (lt_of_le_of_lt s.2 hT)

end

end AmericanCallFullSurfaceMinimaxFactor
