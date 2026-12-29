/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.ContinuousModel
public import AmericanCallFullSurfaceMinimaxFactor.PayoffMartingale
public import AmericanCallFullSurfaceMinimaxFactor.RightLimits

/-!
# The model with jumps

Let `0 < a ≤ T < b`, where `b` is a natural number, and let `κ` be a strike curve that is continuous
on `(0, ∞)` and has the same European price `c` at every time `s > 0`. Let `Q` be a martingale law
of dyadic paths with the Black-Scholes laws as marginals, such that `c` is an exercise bound of `Q`
for `κ` on `[a, b]`. The right limits of the dyadic path form a full-surface model on `[0, T]`, and
in it exercise at every stopping time with values in `[a, T]` is worth exactly `c`
(`exists_jump_model`). At a dyadic time the right limit agrees almost surely with the path, because
the increments of a martingale with these laws are small in mean square.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

universe u

section

variable {Q : Measure (Dyadic₀ → ℝ)} [IsProbabilityMeasure Q] {σ : ℝ}

omit [IsProbabilityMeasure Q] in
theorem integrable_sq_coord (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1)
    (d : Dyadic₀) : Integrable (fun x : Dyadic₀ → ℝ => x d ^ 2) Q := by
  have := integrable_sq_bsLaw σ d.1
  rw [← hlaw d] at this
  exact (integrable_map_measure (f := fun x : Dyadic₀ → ℝ => x d) (g := fun y : ℝ => y ^ 2)
    (by fun_prop) (measurable_pi_apply d).aemeasurable).1 this

omit [IsProbabilityMeasure Q] in
/-- The increments are orthogonal to the past, so their mean square is a difference of second
moments. The bounded test functions of the martingale property are cut-offs of the value at `d`. -/
theorem integral_sq_increment (hmart : IsMartingaleLaw Q)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) {d e : Dyadic₀} (hde : d ≤ e) :
    Integrable (fun x : Dyadic₀ → ℝ => (x e - x d) ^ 2) Q ∧
      ∫ x, (x e - x d) ^ 2 ∂Q = Real.exp (σ ^ 2 * e.1) - Real.exp (σ ^ 2 * d.1) := by
  have hsq := integrable_sq_coord (Q := Q) hlaw
  have hval : ∀ f : Dyadic₀, ∫ x, x f ^ 2 ∂Q = Real.exp (σ ^ 2 * f.1) := fun f => by
    rw [← integral_sq_bsLaw σ f.1, ← hlaw f,
      integral_map (measurable_pi_apply f).aemeasurable (by fun_prop)]
  have hmeas : ∀ f : Dyadic₀, Measurable fun x : Dyadic₀ → ℝ => x f := fun f => measurable_pi_apply f
  have hpos := ae_pos_of_law hlaw
  have hprod : Integrable (fun x : Dyadic₀ → ℝ => (x e - x d) * x d) Q := by
    refine Integrable.mono' ((hsq e).add ((hsq d).const_mul 2))
      (((hmeas e).sub (hmeas d)).mul (hmeas d)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (x e + x d), sq_nonneg (x e - x d), sq_nonneg (x d),
      sq_nonneg (x e)]
  have hzero : ∫ x, (x e - x d) * x d ∂Q = 0 := by
    have hK : ∀ K : ℕ, ∫ x, (x e - x d) * min (max (x d) 0) (K + 1) ∂Q = 0 := by
      intro K
      have hK0 : (0 : ℝ) < K + 1 := by positivity
      have key := hmart.2 d e hde (fun x => min (max (x d) 0) (K + 1) / (K + 1))
        ((((measurable_coord le_rfl).max measurable_const).min measurable_const).div_const _)
        fun x => ⟨div_nonneg (le_min (le_max_right _ _) hK0.le) hK0.le,
          (div_le_one hK0).2 (min_le_right _ _)⟩
      have he : ∀ x : Dyadic₀ → ℝ, (x e - x d) * (min (max (x d) 0) ((K : ℝ) + 1) / (K + 1)) =
          (x e - x d) * min (max (x d) 0) (K + 1) / (K + 1) := fun x => by ring
      simp_rw [he] at key
      rw [integral_div, div_eq_zero_iff] at key
      exact key.resolve_right hK0.ne'
    refine tendsto_nhds_unique (f := fun K : ℕ => ∫ x, (x e - x d) * min (max (x d) 0) (K + 1) ∂Q)
      (l := atTop) ?_ (by simp_rw [hK]; exact tendsto_const_nhds)
    refine tendsto_integral_of_dominated_convergence (fun x => ‖(x e - x d) * x d‖) (fun K => ?_)
      hprod.norm (fun K => ?_) ?_
    · exact (((hmeas e).sub (hmeas d)).mul
        (((hmeas d).max measurable_const).min measurable_const)).aestronglyMeasurable
    · filter_upwards [hpos] with x hx
      rw [norm_mul, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [max_eq_left (hx d).le, Real.norm_of_nonneg (hx d).le,
        Real.norm_of_nonneg (le_min (hx d).le (by positivity))]
      exact min_le_left _ _
    · filter_upwards [hpos] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (x d)
      filter_upwards [eventually_ge_atTop N] with K hNK
      have : (N : ℝ) ≤ K := by exact_mod_cast hNK
      rw [max_eq_left (hx d).le, min_eq_left (by linarith)]
  have hexp : ∀ x : Dyadic₀ → ℝ, (x e - x d) ^ 2 =
      (x e ^ 2 - x d ^ 2) - 2 * ((x e - x d) * x d) := fun x => by ring
  simp_rw [hexp]
  refine ⟨((hsq e).sub (hsq d)).sub (hprod.const_mul 2), ?_⟩
  refine (integral_sub (f := fun x : Dyadic₀ → ℝ => x e ^ 2 - x d ^ 2)
    ((hsq e).sub (hsq d)) (hprod.const_mul 2)).trans ?_
  rw [integral_sub (hsq e) (hsq d), integral_const_mul, hzero, hval, hval]
  ring

/-- A right limit at a dyadic time is almost surely the value there. -/
theorem ae_eq_of_rightLimit (hmart : IsMartingaleLaw Q)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (d : Dyadic₀)
    {w : (Dyadic₀ → ℝ) → ℝ}
    (hw : ∀ᵐ x ∂Q, Tendsto (fun n => x (dyadicCeil n d.1)) atTop (𝓝 (w x))) :
    (fun x => x d) =ᵐ[Q] w := by
  have hinc := fun n => integral_sq_increment hmart hlaw (d := d) (e := dyadicCeil n d.1)
    (Subtype.coe_le_coe.1 (lt_dyadicCeil n d.1).le)
  have hlim : Tendsto (fun n => ENNReal.ofReal
      (∫ x, (x (dyadicCeil n d.1) - x d) ^ 2 ∂Q)) atTop (𝓝 0) := by
    simp_rw [fun n => (hinc n).2]
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n => ((dyadicCeil n d.1).1 : ℝ)) atTop (𝓝 (d.1 : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp
        ((tendsto_dyadicCeil d.1).mono_right nhdsWithin_le_nhds)
    have h2 := ((Real.continuous_exp.tendsto _).comp (h1.const_mul (σ ^ 2))).sub_const
      (Real.exp (σ ^ 2 * d.1))
    rwa [sub_self] at h2
  have hzero : ∫⁻ x, ENNReal.ofReal ((w x - x d) ^ 2) ∂Q = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ x, ENNReal.ofReal ((w x - x d) ^ 2) ∂Q
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((x (dyadicCeil n d.1) - x d) ^ 2)) atTop ∂Q := by
          refine lintegral_congr_ae ?_
          filter_upwards [hw] with x hx
          exact (ENNReal.tendsto_ofReal ((hx.sub_const (x d)).pow 2)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((x (dyadicCeil n d.1) - x d) ^ 2) ∂Q) atTop :=
          lintegral_liminf_le' fun n => (hinc n).1.aemeasurable.ennreal_ofReal
      _ = 0 := by
          simp_rw [fun n => (ofReal_integral_eq_lintegral_ofReal (hinc n).1
            (ae_of_all _ fun x => sq_nonneg _)).symm]
          exact hlim.liminf_eq
  have hwm : AEMeasurable w Q := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun n => (measurable_pi_apply (dyadicCeil n d.1)).aemeasurable) hw
  have hm2 : AEMeasurable (fun x => ENNReal.ofReal ((w x - x d) ^ 2)) Q :=
    ((hwm.sub (measurable_pi_apply d).aemeasurable).pow_const 2).ennreal_ofReal
  filter_upwards [(lintegral_eq_zero_iff' hm2).1 hzero] with x hx
  have h1 : (w x - x d) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hx
  have h2 : w x - x d = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

/-- The regularised path: right limits before the time `B`, and the value at `B` from then on. The
values on a null event are set to `1`. -/
theorem exists_right_regularisation (hmart : IsMartingaleLaw Q)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (B : ℕ) :
    ∃ W : ℝ≥0 → (Dyadic₀ → ℝ) → ℝ, (∀ s, Measurable (W s)) ∧
      (∀ x t, Tendsto (fun s => W s x) (𝓝[>] t) (𝓝 (W t x))) ∧
      ∀ d : Dyadic₀, d.1 ≤ B → (fun x => x d) =ᵐ[Q] W d.1 := by
  classical
  let e : Dyadic₀ := ⟨B, 0, B, by simp⟩
  obtain ⟨G, hGsub, hGm, hG0⟩ : ∃ G ⊆ {x : Dyadic₀ → ℝ | ∀ t : ℝ≥0, t < B →
      ∃ c, Tendsto x (rightFilter t) (𝓝 c)}, MeasurableSet G ∧ ∀ᵐ x ∂Q, x ∈ G := by
    have h := ae_exists_rightLimit hmart hlaw B
    rw [ae_iff] at h
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null h
    refine ⟨Nᶜ, fun x hx => ?_, hNm.compl, measure_eq_zero_iff_ae_notMem.1 hN0⟩
    by_contra hcon
    exact hx (hN hcon)
  let W : ℝ≥0 → (Dyadic₀ → ℝ) → ℝ := fun t => if t < B then
    G.piecewise (fun x => limUnder atTop fun n => x (dyadicCeil n t)) (fun _ => 1) else fun x => x e
  have hWG : ∀ x ∈ G, ∀ t : ℝ≥0, t < B → Tendsto x (rightFilter t) (𝓝 (W t x)) := by
    intro x hx t ht
    obtain ⟨c, hc⟩ := hGsub hx t ht
    have : W t x = c := by
      simp only [W, ht, ite_true, Set.piecewise_eq_of_mem _ _ _ hx]
      exact (hc.comp (tendsto_dyadicCeil_rightFilter t)).limUnder_eq
    rwa [this]
  refine ⟨W, fun s => ?_, fun x t => ?_, fun d hd => ?_⟩
  · by_cases hs : s < B
    · simp only [W, hs, ite_true]
      exact (StronglyMeasurable.limUnder fun n =>
        (measurable_pi_apply (dyadicCeil n s)).stronglyMeasurable).measurable.piecewise hGm measurable_const
    · simp only [W, hs, ite_false]
      exact measurable_pi_apply e
  · by_cases ht : t < B
    swap
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : ¬ s < B := fun h => ht (lt_trans hs h)
      simp only [W, ht, hs', ite_false]
    by_cases hx : x ∈ G
    swap
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      simp only [W, ht, hs.2, ite_true, Set.piecewise_eq_of_notMem _ _ _ hx]
    rw [(closed_nhds_basis (W t x)).tendsto_right_iff]
    rintro V ⟨hV, hVc⟩
    have h1 := (hWG x hx t ht).eventually hV
    rw [rightFilter, eventually_comap] at h1
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' ht).1 h1
    filter_upwards [Ioo_mem_nhdsGT (lt_min hu ht)] with s hs
    have hsu : s < u := lt_of_lt_of_le hs.2 (min_le_left _ _)
    have hsB : s < B := lt_of_lt_of_le hs.2 (min_le_right _ _)
    refine hVc.mem_of_tendsto (hWG x hx s hsB) ?_
    filter_upwards [eventually_rightFilter hsu] with d hd
    exact hu' ⟨hs.1.trans hd.1, hd.2⟩ d rfl
  · rcases hd.lt_or_eq with h | h
    · refine ae_eq_of_rightLimit hmart hlaw d ?_
      filter_upwards [hG0] with x hx
      exact (hWG x hx d.1 h).comp (tendsto_dyadicCeil_rightFilter d.1)
    · have hde : d = e := Subtype.ext h
      refine ae_of_all _ fun x => ?_
      have h' : ¬ d.1 < (B : ℝ≥0) := h ▸ lt_irrefl _
      simp only [W, h', ite_false]
      rw [hde]

end

/-- **Existence of the model with jumps.** -/
theorem exists_jump_model {σ : ℝ} {T b : ℝ≥0} (hb : ∃ m : ℕ, b = m) (hTb : T < b)
    {κ : ℝ≥0 → ℝ} {a : ℝ≥0} (ha : 0 < a) (haT : a ≤ T) (hκ : ContinuousOn κ (Set.Ioi 0))
    (Q : ProbabilityMeasure (Dyadic₀ → ℝ))
    (hlaw : ∀ d : Dyadic₀, (Q : Measure (Dyadic₀ → ℝ)).map (fun x => x d) = bsLaw σ d.1)
    (hmart : IsMartingaleLaw (Q : Measure (Dyadic₀ → ℝ))) {c : ℝ}
    (hprice : ∀ s : ℝ≥0, 0 < s → bsCall σ s (κ s) = c)
    (hstar : IsExerciseBound κ a b c (Q : Measure (Dyadic₀ → ℝ))) :
    ∃ M : FullSurfaceModel.{u} σ T, ∀ τ : M.Ω → Set.Iic T,
      IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
      (∀ ω, a ≤ (τ ω : ℝ≥0)) →
      ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c := by
  obtain ⟨B, rfl⟩ := hb
  set Q₀ : Measure (Dyadic₀ → ℝ) := (Q : Measure (Dyadic₀ → ℝ))
  have hP : IsProbabilityMeasure (Q₀.map (ULift.up : _ → ULift.{u} (Dyadic₀ → ℝ))) :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).2 inferInstance
  obtain ⟨W, hWm, hWr, hWd⟩ := exists_right_regularisation hmart hlaw B
  obtain ⟨Φ, hΦ⟩ := exists_rightVersion.{u} (Q := Q₀) (b := B) (W := fun s ω => W s ω.down)
    (fun s => (hWm s).comp measurable_down) (fun ω t => hWr ω.down t)
    fun d hd => (measurePreserving_down Q₀).quasiMeasurePreserving.ae_eq_comp (hWd d hd)
  exact ⟨rightModel hΦ hlaw hmart hTb, fun τ hτ hτa =>
    exercise_eq_of_rightVersion hΦ hlaw hstar hprice hκ ha hTb haT hτ hτa⟩

end AmericanCallFullSurfaceMinimaxFactor
