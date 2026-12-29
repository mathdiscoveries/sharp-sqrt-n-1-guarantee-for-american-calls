/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction
public import AmericanCallFullSurfaceMinimaxFactor.StrictPrice
public import AmericanCallFullSurfaceMinimaxFactor.Surface
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Equal European prices

Let `σ > 0`, and let all maturities be positive. The real strike at which a call with a given
maturity has a given price is unique. So a strike curve in the sense of `IsStrikeCurve` passes
through every strike with its price `c`. The strikes on such a curve increase strictly with the
maturity. The compared theorem `equal_price_curve` is proved here.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

/-- The common price of an admissible vector lies in `(0, 1)`, the range in which strikes exist. -/
theorem price_mem_Ioo {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0} (hs : 0 < s) {k c : ℝ} (hk : 0 < k)
    (hc : bsCall σ s k = c) : 0 < c ∧ c < 1 := by
  subst hc
  refine ⟨bsCall_pos hσ hs k, ?_⟩
  have := bsCall_strictAnti hσ hs hk
  rwa [bsCall_of_nonpos σ s le_rfl, sub_zero] at this

section
variable {c : ℝ} {K y Θ : ℝ → ℝ}

/-- Strikes at maturities `s` and prices `c` can be read off the strike curve. -/
theorem IsStrikeCurve.eq_of_price (h : IsStrikeCurve c K y Θ) {σ : ℝ} (hσ : 0 < σ) {s : ℝ≥0}
    (hs : 0 < s) {x : ℝ} (hx : bsCall σ s x = c) : x = K (σ ^ 2 * s) :=
  (bsCall_strictAnti hσ hs).injective (hx.trans (h.price σ s hσ hs).symm)

/-- Positivity of the strikes, for the admissibility of strike vectors read off the curve. -/
theorem IsStrikeCurve.pos (h : IsStrikeCurve c K y Θ) {v : ℝ} (hv : 0 < v) : 0 < K v :=
  (h.y_pos v hv).trans (h.y_lt v hv)

theorem IsStrikeCurve.continuousOn (h : IsStrikeCurve c K y Θ) : ContinuousOn K (Set.Ioi 0) :=
  fun v hv => (h.hasDerivAt v hv).continuousAt.continuousWithinAt

/-- Equal prices force larger strikes at later dates: the drift of the strike curve is positive. -/
theorem IsStrikeCurve.strictMonoOn (h : IsStrikeCurve c K y Θ) : StrictMonoOn K (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) h.continuousOn fun v hv => ?_
  rw [interior_Ioi] at hv
  rw [(h.hasDerivAt v hv).deriv]
  have := h.rate_pos v hv
  have := sub_pos.2 (h.y_lt v hv)
  positivity

/-- The form of the curve used for the models: a function of the time `s`, not of the variance time. -/
theorem IsStrikeCurve.strictMono_time (h : IsStrikeCurve c K y Θ) {σ : ℝ} (hσ : 0 < σ) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r < s) : K (σ ^ 2 * r) < K (σ ^ 2 * s) := by
  have hr' : (0 : ℝ) < r := hr
  have hrs' : (r : ℝ) < s := hrs
  have h2 : 0 < σ ^ 2 := by positivity
  exact h.strictMonoOn (mul_pos h2 hr') (mul_pos h2 (hr'.trans hrs'))
    (mul_lt_mul_of_pos_left hrs' h2)

theorem IsStrikeCurve.continuousOn_time (h : IsStrikeCurve c K y Θ) {σ : ℝ} (hσ : 0 < σ) :
    ContinuousOn (fun s : ℝ≥0 => K (σ ^ 2 * s)) (Set.Ioi 0) := by
  refine h.continuousOn.comp (by fun_prop) fun s hs => ?_
  have hs' : (0 : ℝ) < s := hs
  exact mul_pos (by positivity) hs'

end

/-- **The equal-price strike curve.** Let `k` be admissible with all European prices equal to `c`. For
every `s` in `[t_1, T]` there is exactly one real strike at which the European call with maturity `s`
costs `c`, and every curve `κ` of such strikes has `κ(t_i) = k_i` at each exercise date. -/
theorem equal_price_curve (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) :
    (∀ s : Set.Iic T, t 0 ≤ s → ∃! x : ℝ, bsCall σ (s : ℝ≥0) x = c) ∧
    ∀ κ : Set.Iic T → ℝ, (∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) → ∀ i, κ (t i) = k i := by
  obtain ⟨hc0, hc1⟩ := price_mem_Ioo hσ ht0 hk.1 (hc 0)
  have hpos : ∀ s : Set.Iic T, t 0 ≤ s → 0 < (s : ℝ≥0) := fun s hs => ht0.trans_le hs
  refine ⟨fun s hs => ?_, fun κ hκ i => ?_⟩
  · obtain ⟨x, -, hx⟩ := exists_strike σ (s : ℝ≥0) hc0 hc1
    exact ⟨x, hx, fun z hz => (bsCall_strictAnti hσ (hpos s hs)).injective (hz.trans hx.symm)⟩
  · have h0 : t 0 ≤ t i := ht.monotone (Fin.zero_le i)
    exact (bsCall_strictAnti hσ (hpos _ h0)).injective ((hκ _ h0).trans (hc i).symm)

end AmericanCallFullSurfaceMinimaxFactor
