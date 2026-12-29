/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.DyadicTimes
public import Mathlib.Probability.Martingale.Upcrossing
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Right limits of a dyadic martingale

Let `Q` be a martingale law of paths on the dyadic times with the Black-Scholes laws as marginals. For
almost every path and every `t < B`, the values at the dyadic times after `t` have a finite limit as
the times decrease to `t` (`ae_exists_rightLimit`). The proof is Doob's: the upcrossings of an interval
by the path on the multiples of `2 ^ (-n)` have a mean that is bounded in `n`.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The path on the multiples of `2 ^ (-n)`. -/
noncomputable def gridPath (n j : ℕ) (x : Dyadic₀ → ℝ) : ℝ :=
  x ⟨(j : ℝ≥0) / 2 ^ n, n, j, rfl⟩

/-- The dyadic times just after `t`. -/
def rightFilter (t : ℝ≥0) : Filter Dyadic₀ := (𝓝[>] t).comap Subtype.val

theorem tendsto_dyadicCeil_rightFilter (t : ℝ≥0) :
    Tendsto (fun n => dyadicCeil n t) atTop (rightFilter t) :=
  tendsto_comap_iff.2 (tendsto_dyadicCeil t)

instance rightFilter_neBot (t : ℝ≥0) : (rightFilter t).NeBot :=
  (tendsto_dyadicCeil_rightFilter t).neBot

theorem eventually_rightFilter {t u : ℝ≥0} (h : t < u) :
    ∀ᶠ d in rightFilter t, t < d.1 ∧ d.1 < u :=
  tendsto_comap.eventually (Ioo_mem_nhdsGT h)

/-- A dyadic time is a multiple of `2 ^ (-n)` for all large `n`. -/
theorem exists_grid_index (d : Dyadic₀) :
    ∃ m : ℕ, ∀ n, m ≤ n → ∃ i : ℕ, (i : ℝ≥0) / 2 ^ n = d.1 := by
  obtain ⟨m, j, h⟩ := d.2
  refine ⟨m, fun n hn => ⟨j * 2 ^ (n - m), ?_⟩⟩
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [h, Nat.add_sub_cancel_left, pow_add]
  push_cast
  rw [mul_div_mul_right _ _ (by positivity)]

theorem gridPath_eq {n i : ℕ} {d : Dyadic₀} (h : (i : ℝ≥0) / 2 ^ n = d.1) (x : Dyadic₀ → ℝ) :
    gridPath n i x = x d := congrArg x (Subtype.ext h)

theorem grid_lt {n i j : ℕ} {d e : Dyadic₀} (hi : (i : ℝ≥0) / 2 ^ n = d.1)
    (hj : (j : ℝ≥0) / 2 ^ n = e.1) (h : d.1 < e.1) : i < j := by
  rw [← hi, ← hj, div_lt_div_iff_of_pos_right (by positivity)] at h
  exact_mod_cast h

/-- A path that keeps going below `p` and above `q` as the times decrease to `t` has any number of
upcrossings of `[p, q]` before any later dyadic time, on all fine grids. -/
theorem upcrossings_of_frequently {x : Dyadic₀ → ℝ} {t : ℝ≥0} {p q : ℝ} (hpq : p < q)
    (h1 : ∃ᶠ d in rightFilter t, x d < p) (h2 : ∃ᶠ d in rightFilter t, q < x d) (K : ℕ) :
    ∀ e : Dyadic₀, t < e.1 → ∃ m : ℕ, ∀ n, m ≤ n → ∀ i : ℕ, (i : ℝ≥0) / 2 ^ n = e.1 →
      K ≤ upcrossingsBefore p q (gridPath n) i x := by
  induction K with
  | zero => exact fun _ _ => ⟨0, fun _ _ _ _ => Nat.zero_le _⟩
  | succ K ih =>
    intro e he
    obtain ⟨d', hd', hte, hde⟩ := (h2.and_eventually (eventually_rightFilter he)).exists
    obtain ⟨d, hd, htd, hdd⟩ := (h1.and_eventually (eventually_rightFilter hte)).exists
    obtain ⟨m, hm⟩ := ih d htd
    obtain ⟨m₁, hm₁⟩ := exists_grid_index d
    obtain ⟨m₂, hm₂⟩ := exists_grid_index d'
    refine ⟨max m (max m₁ m₂), fun n hn i hi => ?_⟩
    obtain ⟨i₁, hi₁⟩ := hm₁ n (by omega)
    obtain ⟨i₂, hi₂⟩ := hm₂ n (by omega)
    have h12 := grid_lt hi₁ hi₂ hdd
    have h23 := grid_lt hi₂ hi hde
    have hlt := upcrossingsBefore_lt_of_exists_upcrossing (f := gridPath n) (ω := x) (N := i₁) hpq
      le_rfl (by rwa [gridPath_eq hi₁]) h12.le (by rwa [gridPath_eq hi₂])
    have hmono := upcrossingsBefore_mono (f := gridPath n) hpq (show i₂ + 1 ≤ i from h23) x
    exact (Nat.succ_le_of_lt ((hm n (by omega) i₁ hi₁).trans_lt hlt)).trans hmono

/-- The lower limit, over finer and finer grids, of the number of upcrossings of `[p, q]` up to the
time `B`. It is `∞` if these numbers tend to infinity. -/
noncomputable def gridUpcrossings (B : ℕ) (p q : ℝ) (x : Dyadic₀ → ℝ) : ℝ≥0∞ :=
  liminf (fun n => (upcrossingsBefore p q (gridPath n) (B * 2 ^ n + 1) x : ℝ≥0∞)) atTop

/-- The deterministic part of the regularisation. Before the time `B`, `hpos` bounds the path
below, and `h0` and `hbdd` bound it above. With the finite numbers of upcrossings in `hfin` this gives
a finite right limit at `t`. -/
theorem exists_rightLimit {B : ℕ} {x : Dyadic₀ → ℝ} (hpos : ∀ d, 0 < x d)
    (h0 : ∀ d : Dyadic₀, d.1 = 0 → x d < 2)
    (hfin : ∀ p q : ℚ, 0 ≤ p → p < q → gridUpcrossings B p q x ≠ ∞)
    (hbdd : ∃ q : ℕ, 3 ≤ q ∧ gridUpcrossings B 2 q x < 1) {t : ℝ≥0} (ht : t < B) :
    ∃ c, Tendsto x (rightFilter t) (𝓝 c) := by
  obtain ⟨q₀, hq₀, hlt⟩ := hbdd
  have hq₀' : (2 : ℝ) < q₀ := by
    have : (3 : ℝ) ≤ q₀ := by exact_mod_cast hq₀
    linarith
  have hle : ∀ d : Dyadic₀, d.1 < B → x d ≤ q₀ := by
    intro d hd
    by_contra hcon
    push Not at hcon
    refine absurd hlt (not_lt.2 ?_)
    obtain ⟨m, hm⟩ := exists_grid_index d
    refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
    obtain ⟨i, hi⟩ := hm n hn
    have hlt' := upcrossingsBefore_lt_of_exists_upcrossing (f := gridPath n) (ω := x) (N := 0) hq₀'
      le_rfl (h0 ⟨((0 : ℕ) : ℝ≥0) / 2 ^ n, n, 0, rfl⟩ (by simp)) (Nat.zero_le i)
      (by rwa [gridPath_eq hi])
    have hiB : i + 1 ≤ B * 2 ^ n + 1 := by
      rw [← hi, div_lt_iff₀ (by positivity)] at hd
      have : i < B * 2 ^ n := by exact_mod_cast hd
      omega
    have hmono := upcrossingsBefore_mono (f := gridPath n) hq₀' hiB x
    have : 1 ≤ upcrossingsBefore 2 (q₀ : ℝ) (gridPath n) (B * 2 ^ n + 1) x :=
      (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hlt')).trans hmono
    exact_mod_cast this
  have hev := eventually_rightFilter ht
  refine tendsto_of_no_upcrossings (Rat.denseRange_cast (𝕜 := ℝ)) ?_
    (isBoundedUnder_of_eventually_le (a := (q₀ : ℝ)) (hev.mono fun d hd => hle d hd.2))
    (isBoundedUnder_of_eventually_ge (a := (0 : ℝ)) (Eventually.of_forall fun d => (hpos d).le))
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hpq ⟨h1, h2⟩
  have hp : 0 ≤ p := by
    obtain ⟨d, hd⟩ := h1.exists
    exact_mod_cast ((hpos d).trans hd).le
  refine hfin p q hp (by exact_mod_cast hpq) (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
  obtain ⟨K, hK⟩ := exists_nat_ge r
  refine le_trans (show (r : ℝ≥0∞) ≤ (K : ℝ≥0∞) by exact_mod_cast hK) ?_
  obtain ⟨m, hm⟩ := upcrossings_of_frequently hpq h1 h2 K ⟨B, 0, B, by simp⟩ ht
  refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.2 ⟨m, fun n hn => ?_⟩)
  have h3 := hm n hn (B * 2 ^ n) (by push_cast; field_simp)
  exact_mod_cast h3.trans (upcrossingsBefore_mono (f := gridPath n) hpq (Nat.le_succ _) x)

section

variable {Q : Measure (Dyadic₀ → ℝ)} [IsProbabilityMeasure Q] {σ : ℝ}

/-- The events up to the multiples of `2 ^ (-n)`. -/
noncomputable def gridFiltration (n : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Dyadic₀ → ℝ)) where
  seq j := pathAlg ⟨(j : ℝ≥0) / 2 ^ n, n, j, rfl⟩
  mono' i j hij := pathAlg_mono (by
    rw [← Subtype.coe_le_coe]
    have : (i : ℝ≥0) ≤ j := by exact_mod_cast hij
    simp only
    gcongr)
  le' _ := pathAlg_le _

/-- On each grid the path is a martingale in the sense of Mathlib, so Doob's inequality applies. -/
theorem martingale_gridPath (hmart : IsMartingaleLaw Q) (n : ℕ) :
    Martingale (gridPath n) (gridFiltration n) Q := by
  have had : StronglyAdapted (gridFiltration n) (gridPath n) := fun j =>
    (measurable_coord le_rfl).stronglyMeasurable
  refine ⟨had, fun i j hij => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.le _ i) (hmart.1 _)
    (fun A _ _ => (hmart.1 _).integrableOn) (fun A hA _ => ?_)
    (had i).aestronglyMeasurable).symm
  have hA' : MeasurableSet A := Filtration.le _ i _ hA
  have key := hmart.2 ⟨(i : ℝ≥0) / 2 ^ n, n, i, rfl⟩ ⟨(j : ℝ≥0) / 2 ^ n, n, j, rfl⟩
    (by
      rw [← Subtype.coe_le_coe]
      have : (i : ℝ≥0) ≤ j := by exact_mod_cast hij
      simp only
      gcongr) (A.indicator fun _ => 1) (measurable_const.indicator hA)
    fun x => by by_cases hx : x ∈ A <;> simp [hx]
  rw [eq_comm, ← sub_eq_zero, ← integral_sub (hmart.1 _).integrableOn (hmart.1 _).integrableOn,
    ← integral_indicator hA', ← key]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

omit [IsProbabilityMeasure Q] in
theorem ae_pos_of_law (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) :
    ∀ᵐ x ∂Q, ∀ d, 0 < x d := by
  refine ae_all_iff.2 fun d => ?_
  have := bsLaw_ae_pos σ d.1
  rw [← hlaw d] at this
  exact ae_of_ae_map (measurable_pi_apply d).aemeasurable this

/-- Doob's upcrossing inequality, uniformly over the grids. -/
theorem lintegral_gridUpcrossings_le (hmart : IsMartingaleLaw Q)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (B : ℕ) {p q : ℝ} (hp : 0 ≤ p)
    (hpq : p < q) :
    Measurable (gridUpcrossings B p q) ∧
      ∫⁻ x, gridUpcrossings B p q x ∂Q ≤ ENNReal.ofReal (1 / (q - p)) := by
  have hm : ∀ n, Measurable fun x =>
      (upcrossingsBefore p q (gridPath n) (B * 2 ^ n + 1) x : ℝ≥0∞) := fun n =>
    measurable_from_top.comp ((martingale_gridPath hmart n).1.measurable_upcrossingsBefore hpq)
  refine ⟨.liminf hm, (lintegral_liminf_le hm).trans ?_⟩
  refine liminf_le_of_le (by isBoundedDefault) fun c hc => ?_
  obtain ⟨n, hn⟩ := hc.exists
  refine hn.trans ?_
  have hM := martingale_gridPath hmart n
  have hU := hM.submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part p q (B * 2 ^ n + 1)
  have hle : ∫ x, (gridPath n (B * 2 ^ n + 1) x - p)⁺ ∂Q ≤ 1 := by
    have hone : ∫ x, gridPath n (B * 2 ^ n + 1) x ∂Q = 1 := by
      rw [← integral_id_bsLaw σ (((B * 2 ^ n + 1 : ℕ) : ℝ≥0) / 2 ^ n),
        ← hlaw ⟨((B * 2 ^ n + 1 : ℕ) : ℝ≥0) / 2 ^ n, n, _, rfl⟩,
        integral_map (measurable_pi_apply _).aemeasurable (by fun_prop)]
      rfl
    rw [← hone]
    refine integral_mono_ae ((hmart.1 _).sub (integrable_const p)).pos_part (hmart.1 _) ?_
    filter_upwards [ae_pos_of_law hlaw] with x hx
    exact max_le (sub_le_self _ hp) (hx _).le
  have hi : Integrable (fun x => (upcrossingsBefore p q (gridPath n) (B * 2 ^ n + 1) x : ℝ)) Q :=
    hM.1.integrable_upcrossingsBefore hpq
  have he : ∫⁻ x, (upcrossingsBefore p q (gridPath n) (B * 2 ^ n + 1) x : ℝ≥0∞) ∂Q =
      ENNReal.ofReal (∫ x, (upcrossingsBefore p q (gridPath n) (B * 2 ^ n + 1) x : ℝ) ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => Nat.cast_nonneg _)]
    exact lintegral_congr fun x => (ENNReal.ofReal_natCast _).symm
  rw [he]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (sub_pos.2 hpq), mul_comm]
  exact hU.trans hle

/-- **Right limits.** Almost every path has a finite right limit along the dyadic times at every time
before `B`. -/
theorem ae_exists_rightLimit (hmart : IsMartingaleLaw Q)
    (hlaw : ∀ d : Dyadic₀, Q.map (fun x => x d) = bsLaw σ d.1) (B : ℕ) :
    ∀ᵐ x ∂Q, ∀ t : ℝ≥0, t < B → ∃ c, Tendsto x (rightFilter t) (𝓝 c) := by
  have hfin : ∀ᵐ x ∂Q, ∀ p q : ℚ, 0 ≤ p → p < q → gridUpcrossings B p q x ≠ ∞ := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases h : 0 ≤ p ∧ p < q
    · have := lintegral_gridUpcrossings_le hmart hlaw B (p := p) (q := q) (by exact_mod_cast h.1)
        (by exact_mod_cast h.2)
      filter_upwards [ae_lt_top this.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top this.2)]
        with x hx _ _
      exact hx.ne
    · exact ae_of_all _ fun x h1 h2 => absurd ⟨h1, h2⟩ h
  have hbdd : ∀ᵐ x ∂Q, ∃ q : ℕ, 3 ≤ q ∧ gridUpcrossings B 2 q x < 1 := by
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto' (f := fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1)))
      (x := atTop) ?_ fun j => ?_) zero_le
    · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    · have h3 : (2 : ℝ) < ((j + 3 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      obtain ⟨hm, hl⟩ := lintegral_gridUpcrossings_le hmart hlaw B (p := 2) (by norm_num) h3
      have hM := mul_meas_ge_le_lintegral (μ := Q) hm 1
      rw [one_mul] at hM
      refine (measure_mono fun x hx => ?_).trans (hM.trans (hl.trans (le_of_eq ?_)))
      · simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hx ⊢
        exact hx (j + 3) (by omega)
      · congr 2; push_cast; ring
  have h0 : ∀ᵐ x ∂Q, ∀ d : Dyadic₀, d.1 = 0 → x d < 2 := by
    refine ae_all_iff.2 fun d => ?_
    by_cases hd : d.1 = 0
    · have h1 : ∀ᵐ y ∂bsLaw σ d.1, y < 2 := by
        rw [hd, bsLaw, ae_map_iff (measurable_bsMap σ 0).aemeasurable measurableSet_Iio,
          gaussianReal_zero_var, ae_dirac_eq]
        simp
      rw [← hlaw d] at h1
      filter_upwards [ae_of_ae_map (measurable_pi_apply d).aemeasurable h1] with x hx _
      exact hx
    · exact ae_of_all _ fun x h => absurd h hd
  filter_upwards [ae_pos_of_law hlaw, h0, hfin, hbdd] with x h1 h2 h3 h4 t ht
  exact exists_rightLimit h1 h2 h3 h4 ht

end

end AmericanCallFullSurfaceMinimaxFactor
