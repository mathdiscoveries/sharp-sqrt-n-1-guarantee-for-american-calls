/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BlackScholes
public import AmericanCallFullSurfaceMinimaxFactor.Curve
public import AmericanCallFullSurfaceMinimaxFactor.EqualPrice
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Process.HittingTime

/-!
# No attainment with continuous paths

The compared theorem `no_attainment_with_continuous_paths` is proved here. Its core is
`not_all_exercise_eq`: take a full-surface model whose paths are almost surely continuous, let
`a < T`, let the strike curve be nonnegative at `a` and strictly increasing and continuous on
`[a, T]`, and let the price at time `a` be above the curve with positive probability. Then the
stopping times with values in `[a, T]` do not all have the same value. The proof looks at the price
on finer and finer grids and exercises at the first grid time at which the price is not above the
curve. Optional stopping turns equal values into an identity for the mean rise of the curve, one
side of which tends to zero.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

section
universe u
variable {σ : ℝ} {T : ℝ≥0}

/-- The times at which the stopping rules of the proof look at the price: `n + 2` equally spaced times
from `a`, cut off at the horizon. -/
noncomputable def watchTime (a : Set.Iic T) (n j : ℕ) : Set.Iic T :=
  ⟨min ((a : ℝ≥0) + j * (T / (n + 1))) T, min_le_right _ _⟩

theorem watchTime_zero (a : Set.Iic T) (n : ℕ) : watchTime a n 0 = a := by
  apply Subtype.ext; simp [watchTime, Set.mem_Iic.1 a.2]

theorem watchTime_last (a : Set.Iic T) (n : ℕ) : (watchTime a n (n + 1) : ℝ≥0) = T := by
  have : ((n + 1 : ℕ) : ℝ≥0) * (T / (n + 1)) = T := by
    push_cast; exact mul_div_cancel₀ _ (by positivity)
  simp only [watchTime, this]
  exact min_eq_right le_add_self

theorem watchTime_mono (a : Set.Iic T) (n : ℕ) : Monotone (watchTime a n) := fun i j hij => by
  refine min_le_min_right T (add_le_add_right ?_ _)
  exact mul_le_mul_left (by exact_mod_cast hij) _

theorem le_watchTime (a : Set.Iic T) (n j : ℕ) : a ≤ watchTime a n j :=
  (watchTime_zero a n).symm.le.trans (watchTime_mono a n (Nat.zero_le j))

theorem watchTime_dist (a : Set.Iic T) (n j : ℕ) :
    dist (watchTime a n j) (watchTime a n (j + 1)) ≤ (T : ℝ) / (n + 1) := by
  rw [Subtype.dist_eq, NNReal.dist_eq]
  simp only [watchTime, NNReal.coe_min, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
    NNReal.coe_natCast, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  have h0 : (0 : ℝ) ≤ (T : ℝ) / (n + 1) := by positivity
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), abs_sub_comm, abs_le]
  constructor <;> nlinarith

/-- Integrability of a process read at a bounded stopping index, for the processes compared in
`not_all_exercise_eq`. -/
theorem integrable_at_index {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝒢 : Filtration ℕ m} {J : Ω → ℕ} (hJ : IsStoppingTime 𝒢 (fun ω => (J ω : WithTop ℕ))) {N : ℕ}
    (hN : ∀ ω, J ω ≤ N) {f : ℕ → Ω → ℝ} (hf : ∀ j, Integrable (f j) P) :
    Integrable (fun ω => f (J ω) ω) P :=
  integrable_stoppedValue ℕ hJ hf (N := N) fun ω => WithTop.coe_le_coe.2 (hN ω)

/-- Optional stopping at a bounded index, as an equality of means. -/
theorem integral_at_index {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : Filtration ℕ m} {J : Ω → ℕ} (hJ : IsStoppingTime 𝒢 (fun ω => (J ω : WithTop ℕ))) {N : ℕ}
    (hN : ∀ ω, J ω ≤ N) {f : ℕ → Ω → ℝ} (hf : Martingale f 𝒢 P) :
    ∫ ω, f (J ω) ω ∂P = ∫ ω, f 0 ω ∂P := by
  have h0 : IsStoppingTime 𝒢 (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) := isStoppingTime_const _ 0
  have hle : (fun _ : Ω => ((0 : ℕ) : WithTop ℕ)) ≤ fun ω => (J ω : WithTop ℕ) :=
    fun ω => WithTop.coe_le_coe.2 (Nat.zero_le _)
  have hbd : ∀ ω, (J ω : WithTop ℕ) ≤ N := fun ω => WithTop.coe_le_coe.2 (hN ω)
  have h1 : ∫ ω, f 0 ω ∂P ≤ ∫ ω, f (J ω) ω ∂P :=
    hf.submartingale.expected_stoppedValue_mono h0 hJ hle hbd
  have h2 : ∫ ω, -f 0 ω ∂P ≤ ∫ ω, -f (J ω) ω ∂P :=
    hf.neg.submartingale.expected_stoppedValue_mono h0 hJ hle hbd
  simp only [integral_neg] at h2
  linarith

/-- The contradiction behind `no_attainment_with_continuous_paths`. The rule for the grid with index `n`
exercises at the first grid time at which the price is at most the strike. If all rules had the value `c`,
the mean rise of the strike up to that time would tend to zero with the mesh. But a path that starts above
the curve stays above it for some time, so the rise is bounded below on an event of positive
probability. -/
theorem not_all_exercise_eq (M : FullSurfaceModel.{u} σ T)
    (hc : ∀ᵐ ω ∂M.P, Continuous fun s : Set.Iic T => M.price s ω) (a : Set.Iic T)
    (haT : (a : ℝ≥0) < T) (κ : Set.Iic T → ℝ) (hκ0 : 0 ≤ κ a)
    (hκm : ∀ r s, a ≤ r → r < s → κ r < κ s) (hκc : ContinuousOn κ (Set.Ici a))
    (hpos : 0 < M.P {ω | κ a < M.price a ω}) (c : ℝ)
    (h : ∀ τ : M.Ω → Set.Iic T,
      IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
      (∀ ω, a ≤ τ ω) → ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c) : False := by
  classical
  have hκle : ∀ r s, a ≤ r → r ≤ s → κ r ≤ κ s := fun r s hr hs =>
    hs.eq_or_lt.elim (fun e => e ▸ le_rfl) fun hlt => (hκm r s hr hlt).le
  have hcomp : CompactSpace (Set.Iic T) := by
    rw [← isCompact_iff_compactSpace, ← Set.Icc_bot]; exact isCompact_Icc
  set u : ℕ → ℕ → M.Ω → ℝ := fun n j ω => M.price (watchTime a n j) ω - κ (watchTime a n j) with hu
  set J : ℕ → M.Ω → ℕ := fun n => hittingBtwn (u n) (Set.Iic 0) 0 (n + 1) with hJ
  have hJle : ∀ n ω, J n ω ≤ n + 1 := fun n ω => hittingBtwn_le ω
  have hmem : ∀ n ω, J n ω < n + 1 → u n (J n ω) ω ≤ 0 := fun n ω hl =>
    hittingBtwn_mem_set_of_hittingBtwn_lt hl
  have hnot : ∀ n ω j, j < J n ω → 0 < u n j ω := fun n ω j hj =>
    not_le.1 (notMem_of_lt_hittingBtwn hj (Nat.zero_le j))
  let 𝒢 : ℕ → Filtration ℕ M.mΩ := fun n =>
    ⟨fun j => M.filtration (watchTime a n j), fun i j hij => M.filtration.mono (watchTime_mono a n hij),
      fun j => M.filtration.le _⟩
  have hmart : ∀ n, Martingale (fun j => M.price (watchTime a n j)) (𝒢 n) M.P := fun n =>
    ⟨fun j => M.martingale.1 _, fun i j hij => M.martingale.2 _ _ (watchTime_mono a n hij)⟩
  have hst : ∀ n, IsStoppingTime (𝒢 n) (fun ω => (J n ω : WithTop ℕ)) := fun n =>
    Adapted.isStoppingTime_hittingBtwn
      (fun j => ((hmart n).1 j).measurable.sub_const _) measurableSet_Iic
  have hint : ∀ n (f : ℕ → M.Ω → ℝ), (∀ j, Integrable (f j) M.P) →
      Integrable (fun ω => f (J n ω) ω) M.P := fun n f hf => integrable_at_index (hst n) (hJle n) hf
  have hstop : ∀ n, IsStoppingTime M.filtration
      (fun ω => ((watchTime a n (J n ω) : Set.Iic T) : WithTop (Set.Iic T))) := by
    intro n r
    have : {ω | ((watchTime a n (J n ω) : Set.Iic T) : WithTop (Set.Iic T)) ≤ r} =
        ⋃ j, ⋃ (_ : watchTime a n j ≤ r), {ω | J n ω = j} := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj => ?_
    have := (hst n).measurableSet_eq j
    exact M.filtration.mono hj _ (by simpa using! this)
  have hMint : ∀ s, Integrable (M.price s) M.P := M.martingale.integrable
  have hMstop : ∀ n, ∫ ω, M.price (watchTime a n (J n ω)) ω ∂M.P = ∫ ω, M.price a ω ∂M.P := by
    intro n
    have := integral_at_index (hst n) (hJle n) (hmart n)
    simpa only [watchTime_zero] using this
  have hYint : ∀ s, Integrable (fun ω => max (M.price s ω - κ s) 0) M.P := fun s =>
    ((hMint s).sub (integrable_const _)).pos_part
  have hNint : ∀ s, Integrable (fun ω => max (κ s - M.price s ω) 0) M.P := fun s =>
    ((integrable_const _).sub (hMint s)).pos_part
  set Z : ℕ → M.Ω → ℝ := fun n ω => κ (watchTime a n (J n ω)) - κ a with hZ
  set G : ℕ → M.Ω → ℝ := fun n ω =>
    max (κ (watchTime a n (J n ω)) - M.price (watchTime a n (J n ω)) ω) 0 -
      max (κ a - M.price a ω) 0 with hG
  have hZ0 : ∀ n ω, 0 ≤ Z n ω := fun n ω => sub_nonneg.2 (hκle _ _ le_rfl (le_watchTime a n _))
  have hZint : ∀ n, Integrable (Z n) M.P := fun n =>
    (hint n (fun j _ => κ (watchTime a n j)) fun j => integrable_const _).sub (integrable_const _)
  have hGint : ∀ n, Integrable (G n) M.P := fun n =>
    (hint n (fun j ω => max (κ (watchTime a n j) - M.price (watchTime a n j) ω) 0)
      fun j => hNint _).sub (hNint a)
  have hZG : ∀ n, ∫ ω, Z n ω ∂M.P = ∫ ω, G n ω ∂M.P := by
    intro n
    have e1 := h _ (hstop n) fun ω => le_watchTime a n _
    have e2 := h (fun _ => a) (isStoppingTime_const _ a) fun _ => le_rfl
    have i1 := hint n (fun j ω => max (M.price (watchTime a n j) ω - κ (watchTime a n j)) 0)
      fun j => hYint _
    have i2 := hint n (fun j ω => M.price (watchTime a n j) ω) fun j => hMint _
    have key : ∀ ω, Z n ω = G n ω + ((M.price (watchTime a n (J n ω)) ω - M.price a ω) -
        (max (M.price (watchTime a n (J n ω)) ω - κ (watchTime a n (J n ω))) 0 -
          max (M.price a ω - κ a) 0)) := by
      intro ω
      have pn : ∀ x y : ℝ, max (x - y) 0 - max (y - x) 0 = x - y := fun x y => by
        rcases le_total x y with hxy | hxy
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have := pn (M.price (watchTime a n (J n ω)) ω) (κ (watchTime a n (J n ω)))
      have := pn (M.price a ω) (κ a)
      simp only [hZ, hG]; linarith
    simp_rw [key]
    have e3 := integral_add (hGint n) ((i2.sub (hMint a)).sub (i1.sub (hYint a)))
    have e4 := integral_sub (i2.sub (hMint a)) (i1.sub (hYint a))
    have e5 := integral_sub i2 (hMint a)
    have e6 := integral_sub i1 (hYint a)
    simp only [Pi.sub_apply] at e3 e4 e5 e6
    have e7 := hMstop n
    rw [e3, e4, e5, e6, e7, e1, e2]
    ring
  -- almost surely every observed price is nonnegative
  have hnn : ∀ᵐ ω ∂M.P, ∀ n j, 0 ≤ M.price (watchTime a n j) ω := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun j => ?_
    have := (M.law (watchTime a n j)).ae_iff (p := fun y => 0 < y)
      (measurableSet_setOfPred.1 (measurableSet_Ioi (a := (0 : ℝ))))
    exact (this.2 (bsLaw_ae_pos σ _)).mono fun ω hω => hω.le
  set κT := κ ⟨T, le_rfl⟩ with hκT
  have hκT' : ∀ s, a ≤ s → κ s ≤ κT := fun s hs => hκle _ _ hs s.2
  have hκnn : ∀ s, a ≤ s → 0 ≤ κ s := fun s hs => hκ0.trans (hκle _ _ le_rfl hs)
  have hJ0 : ∀ n ω, M.price a ω ≤ κ a → J n ω = 0 := by
    intro n ω hω
    by_contra hne
    have := hnot n ω 0 (Nat.pos_of_ne_zero hne)
    simp only [hu, watchTime_zero] at this; linarith
  have hGlim : ∀ᵐ ω ∂M.P, Tendsto (fun n => G n ω) atTop (𝓝 0) := by
    filter_upwards [hc] with ω hω
    rcases le_or_gt (M.price a ω) (κ a) with hle | hlt
    · have : ∀ n, G n ω = 0 := fun n => by simp only [hG, hJ0 n ω hle, watchTime_zero, sub_self]
      simp only [this, tendsto_const_nhds]
    set g : Set.Iic T → ℝ := fun s => M.price (max a s) ω - κ (max a s) with hg
    have hgc : Continuous g := by
      refine (hω.comp (continuous_const.max continuous_id)).sub ?_
      exact hκc.comp_continuous (continuous_const.max continuous_id) fun s => le_max_left _ _
    have hgu := CompactSpace.uniformContinuous_of_continuous hgc
    have hgs : ∀ n j, g (watchTime a n j) = u n j ω := fun n j => by
      simp only [hg, hu, max_eq_right (le_watchTime a n j)]
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 hgu ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hstep : (T : ℝ) / (n + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h2 : max (κ a - M.price a ω) 0 = 0 := max_eq_right (by linarith)
    simp only [hG, h2, sub_zero, Real.dist_eq, abs_of_nonneg (le_max_right _ (0 : ℝ))]
    refine max_lt ?_ hε
    rcases lt_or_ge 0 (u n (J n ω) ω) with hp | hp
    · simp only [hu] at hp; linarith
    obtain ⟨j, hj⟩ : ∃ j, J n ω = j + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      rw [h0] at hp; simp only [hu, watchTime_zero] at hp; linarith
    have h3 := hnot n ω j (by omega)
    have h4 := hδ' ((watchTime_dist a n j).trans_lt hstep)
    rw [Real.dist_eq, hgs, hgs, ← hj] at h4
    have h5 := (abs_lt.1 h4).2
    have h6 : u n (J n ω) ω = M.price (watchTime a n (J n ω)) ω - κ (watchTime a n (J n ω)) := rfl
    linarith
  have hGbd : ∀ n, ∀ᵐ ω ∂M.P, ‖G n ω‖ ≤ κT := by
    intro n
    filter_upwards [hnn] with ω hω
    have h1 : ∀ s, a ≤ s → 0 ≤ M.price s ω → 0 ≤ max (κ s - M.price s ω) 0 ∧
        max (κ s - M.price s ω) 0 ≤ κT := fun s hs h0 =>
      ⟨le_max_right _ _, max_le (by linarith [hκT' s hs]) ((hκnn s hs).trans (hκT' s hs))⟩
    have h2 := h1 _ (le_watchTime a n (J n ω)) (hω n _)
    have h3 := h1 a le_rfl (by simpa [watchTime_zero] using hω n 0)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> simp only [hG] <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hlim : Tendsto (fun n => ∫ ω, Z n ω ∂M.P) atTop (𝓝 0) := by
    simp_rw [hZG]
    have := tendsto_integral_of_dominated_convergence (fun _ => κT)
      (fun n => (hGint n).aestronglyMeasurable) (integrable_const _) hGbd hGlim
    simpa using this
  -- Fatou's lemma
  have hfat : ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Z n ω)) atTop ∂M.P = 0 := by
    refine le_antisymm ?_ (zero_le)
    refine (lintegral_liminf_le' fun n => (hZint n).aemeasurable.ennreal_ofReal).trans ?_
    have : (fun n => ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂M.P) =
        fun n => ENNReal.ofReal (∫ ω, Z n ω ∂M.P) := funext fun n =>
      (ofReal_integral_eq_lintegral_ofReal (hZint n) (ae_of_all _ (hZ0 n))).symm
    rw [this, (ENNReal.tendsto_ofReal hlim).liminf_eq, ENNReal.ofReal_zero]
  rw [lintegral_eq_zero_iff' (AEMeasurable.liminf fun n =>
    (hZint n).aemeasurable.ennreal_ofReal)] at hfat
  have hall : ∀ᵐ ω ∂M.P, ¬ κ a < M.price a ω := by
    filter_upwards [hc, hfat] with ω hω hf hlt
    have hev : ∀ᶠ s in 𝓝[Set.Ici a] a, 0 < M.price s ω - κ s := by
      have : ContinuousWithinAt (fun s => M.price s ω - κ s) (Set.Ici a) a :=
        hω.continuousWithinAt.sub (hκc a (Set.mem_Ici.2 le_rfl))
      exact this.eventually (lt_mem_nhds (by linarith))
    have hTa : a < (⟨T, le_rfl⟩ : Set.Iic T) := haT
    obtain ⟨r, hr, hr'⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hTa).1 hev
    have hr1 : a < r := hr
    have hge : ∀ n, r ≤ watchTime a n (J n ω) := by
      intro n
      rcases (hJle n ω).eq_or_lt with he | hl
      · have : (watchTime a n (J n ω) : ℝ≥0) = T := by rw [he, watchTime_last]
        exact Subtype.coe_le_coe.1 ((Set.mem_Iic.1 r.2).trans this.ge)
      · by_contra hcon
        have := hr' ⟨le_watchTime a n (J n ω), not_le.1 hcon⟩
        exact absurd (hmem n ω hl) (not_le.2 this)
    have hZge : ENNReal.ofReal (κ r - κ a) ≤ liminf (fun n => ENNReal.ofReal (Z n ω)) atTop :=
      le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n =>
        ENNReal.ofReal_le_ofReal (sub_le_sub_right (hκle _ _ hr1.le (hge n)) _))
    rw [show liminf (fun n => ENNReal.ofReal (Z n ω)) atTop = 0 from hf] at hZge
    have := hκm a r le_rfl hr1
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hZge
    linarith
  exact hpos.ne' (by simpa using ae_iff.1 hall)

end

/-- **No attainment with continuous paths.** Let `k`, `c` and `κ` be as in `exercise_at_any_time`. No
full-surface model whose paths are almost surely continuous has `E[(M_τ - κ(τ))^+] = c` for every
stopping time `τ` with values in `[t_1, T]`. In particular no model in the class `C` has this
property. -/
theorem no_attainment_with_continuous_paths.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c)
    (κ : Set.Iic T → ℝ) (hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) :
    ¬ ∃ M : FullSurfaceModel.{u} σ T,
      (∀ᵐ ω ∂M.P, Continuous fun s : Set.Iic T => M.price s ω) ∧
      ∀ τ : M.Ω → Set.Iic T,
        IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
        (∀ ω, t 0 ≤ τ ω) → ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c := by
  rintro ⟨M, hM, h⟩
  obtain ⟨hc0, hc1⟩ := price_mem_Ioo hσ ht0 hk.1 (hc 0)
  obtain ⟨K, y, Θ, hK⟩ := exists_strikeCurve hc0 hc1
  have hpos : ∀ s : Set.Iic T, t 0 ≤ s → 0 < (s : ℝ≥0) := fun s hs => ht0.trans_le hs
  have hκK : ∀ s : Set.Iic T, t 0 ≤ s → κ s = K (σ ^ 2 * (s : ℝ≥0)) := fun s hs =>
    hK.eq_of_price hσ (hpos s hs) (hκ s hs)
  have h0n : t 0 < t (Fin.last n) := ht (Fin.lt_def.2 (show 0 < n from hn))
  have haT : (t 0 : ℝ≥0) < T := (Subtype.coe_lt_coe.2 h0n).trans_eq htT
  refine not_all_exercise_eq M hM (t 0) haT κ ?_ ?_ ?_ ?_ c h
  · rw [hκK _ le_rfl]
    have : (0 : ℝ) < (t 0 : ℝ≥0) := ht0
    exact (hK.pos (by positivity)).le
  · intro r s hr hrs
    rw [hκK r hr, hκK s (hr.trans hrs.le)]
    exact hK.strictMono_time hσ (hpos r hr) hrs
  · refine ContinuousOn.congr ?_ hκK
    exact (hK.continuousOn_time hσ).comp continuous_subtype_val.continuousOn fun s hs => hpos s hs
  · rw [pos_iff_ne_zero]
    intro h0
    have h1 := h (fun _ => t 0) (isStoppingTime_const _ (t 0)) fun _ => le_rfl
    have h2 : ∫ ω, max (M.price (t 0) ω - κ (t 0)) 0 ∂M.P = 0 := by
      refine integral_eq_zero_of_ae ?_
      have : ∀ᵐ ω ∂M.P, ¬ κ (t 0) < M.price (t 0) ω := by rw [ae_iff]; simpa using h0
      exact this.mono fun ω hω => max_eq_right (by linarith)
    exact hc0.ne' (h1.symm.trans h2)

end AmericanCallFullSurfaceMinimaxFactor
