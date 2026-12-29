/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.BlockSums
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Constants for the blocks

The variance times `[a, b]` are cut into blocks on which the strike curve is almost constant. This
file defines `BlockBounds`, the list of estimates that make a block length `ρ` good enough, and
proves in `exists_blockBounds` that such constants exist. It also bounds the number of steps that
end a block. -/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open Set Filter Topology

/-- Estimates on the compact set of variance times `[a / 2, b + 1]` and of log prices `[-S, S]`. The
density `logDensity` lies between `m` and `F` there, and over times at most `3 * ρ` apart the
density, the slope of the strike curve and the logarithm of the strike change by small amounts,
measured by `η`. -/
structure BlockBounds (K y Θ : ℝ → ℝ) (a b R S F η m ω ρ : ℝ) : Prop where
  η_pos : 0 < η
  η_le : η ≤ 1 / 8
  m_pos : 0 < m
  m_le : η * m ≤ 1
  ω_nonneg : 0 ≤ ω
  ω_le : ω ≤ η * m
  ρ_pos : 0 < ρ
  ρ_le : ρ ≤ 1 / 3
  R_le : R ≤ S
  S_nonneg : 0 ≤ S
  F_nonneg : 0 ≤ F
  log_low : ∀ v ∈ Icc (a / 2) (b + 1), -S ≤ Real.log (y v)
  log_strike : ∀ v ∈ Icc (a / 2) (b + 1), Real.log (K v) ≤ S
  le_density : ∀ v ∈ Icc (a / 2) (b + 1), ∀ u, |u| ≤ S → m ≤ logDensity v u
  density_le : ∀ v ∈ Icc (a / 2) (b + 1), ∀ u, logDensity v u ≤ F
  rate_mul : ∀ v ∈ Icc (a / 2) (b + 1), Θ v * (ω * (2 * S + 1)) ≤ η * m / 2
  density_osc : ∀ v ∈ Icc (a / 2) (b + 1), ∀ v' ∈ Icc (a / 2) (b + 1), |v - v'| ≤ 3 * ρ →
    ∀ u u', |u| ≤ S → |u - u'| ≤ ρ → logDensity v u ≤ logDensity v' u' + ω
  slope_osc : ∀ v ∈ Icc (a / 2) (b + 1), ∀ v' ∈ Icc (a / 2) (b + 1), |v - v'| ≤ 3 * ρ →
    Θ v * (K v - y v) / 2 ≤ (1 + η) * (Θ v' * (K v' - y v') / 2)
  log_osc : ∀ v ∈ Icc (a / 2) (b + 1), ∀ v' ∈ Icc (a / 2) (b + 1), |v - v'| ≤ 3 * ρ →
    Real.log (K v) - Real.log (K v') ≤ η

/-- A modulus of continuity on a compact set, in the form in which the blocks use it. -/
theorem block_modulus {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {s : Set X} (hs : IsCompact s)
    (hf : ContinuousOn f s) {e : ℝ} (he : 0 < e) :
    ∃ r > 0, ∀ x ∈ s, ∀ z ∈ s, dist x z ≤ r → f x ≤ f z + e := by
  obtain ⟨r, hr, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (hs.uniformContinuousOn_of_continuous hf) e he
  refine ⟨r, hr, fun x hx z hz hxz => ?_⟩
  have := (abs_le.1 (Real.dist_eq _ _ ▸ h x hx z hz hxz)).2
  linarith

variable {c : ℝ} {K y Θ : ℝ → ℝ}

theorem IsStrikeCurve.strike_pos (h : IsStrikeCurve c K y Θ) {v : ℝ} (hv : 0 < v) : 0 < K v :=
  (h.y_pos v hv).trans (h.y_lt v hv)

theorem IsStrikeCurve.continuousOn_strike (h : IsStrikeCurve c K y Θ) : ContinuousOn K (Ioi 0) :=
  fun v hv => (h.hasDerivAt v hv).continuousAt.continuousWithinAt

/-- The strikes of the walk are monotone in the step because of this. -/
theorem IsStrikeCurve.monotoneOn (h : IsStrikeCurve c K y Θ) : MonotoneOn K (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) h.continuousOn_strike ?_ ?_
  · rw [interior_Ioi]
    exact fun v hv => (h.hasDerivAt v hv).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro v hv
    rw [(h.hasDerivAt v hv).deriv]
    have := sub_pos.2 (h.y_lt v hv)
    have := h.rate_pos v hv
    positivity

/-- The range `S` of log prices and the upper bound `F` of the density depend only on the curve, the
times and `R`. The slack `η` can be chosen after them. -/
theorem exists_blockBounds (h : IsStrikeCurve c K y Θ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (R : ℝ) :
    ∃ S F : ℝ, 0 ≤ F ∧ ∀ η, 0 < η → η ≤ 1 / 8 → ∃ m ω ρ, BlockBounds K y Θ a b R S F η m ω ρ := by
  set I := Icc (a / 2) (b + 1) with hI
  have hIc : IsCompact I := isCompact_Icc
  have hIne : I.Nonempty := nonempty_Icc.2 (by linarith)
  have hI0 : I ⊆ Ioi 0 := fun v hv => lt_of_lt_of_le (by positivity : (0 : ℝ) < a / 2) hv.1
  have hyc : ContinuousOn (fun v => Real.log (y v)) I :=
    (h.continuousOn_y.mono hI0).log fun v hv => (h.y_pos v (hI0 hv)).ne'
  have hKc : ContinuousOn (fun v => Real.log (K v)) I :=
    (h.continuousOn_strike.mono hI0).log fun v hv => (h.strike_pos (hI0 hv)).ne'
  have hΘc := h.continuousOn_rate.mono hI0
  have hψc : ContinuousOn (fun v => Θ v * (K v - y v) / 2) I :=
    (hΘc.mul ((h.continuousOn_strike.mono hI0).sub (h.continuousOn_y.mono hI0))).div_const 2
  obtain ⟨S₁, hS₁⟩ := hIc.exists_bound_of_continuousOn hyc
  obtain ⟨S₂, hS₂⟩ := hIc.exists_bound_of_continuousOn hKc
  obtain ⟨Θ₂, hΘ₂⟩ := hIc.exists_bound_of_continuousOn hΘc
  set S := max |R| (max S₁ S₂) with hS
  have hS0 : 0 ≤ S := (abs_nonneg R).trans (le_max_left _ _)
  refine ⟨S, (√(Real.pi * a))⁻¹, by positivity, fun η hη hη1 => ?_⟩
  set C : Set (ℝ × ℝ) := I ×ˢ Icc (-S - 1) (S + 1) with hC
  have hCc : IsCompact C := hIc.prod isCompact_Icc
  have hfc : ContinuousOn (fun p : ℝ × ℝ => logDensity p.1 p.2) C :=
    block_continuousOn.mono (prod_mono hI0 (subset_univ _))
  obtain ⟨p₀, hp₀, hmin⟩ := hCc.exists_isMinOn (hIne.prod (nonempty_Icc.2 (by linarith))) hfc
  obtain ⟨v₀, hv₀, hψmin⟩ := hIc.exists_isMinOn hIne hψc
  set m := min (logDensity p₀.1 p₀.2) 1
  have hm : 0 < m := lt_min (block_logDensity_pos (hI0 hp₀.1) _) one_pos
  set Θ₃ := max Θ₂ 1
  have hΘ₃ : 0 < Θ₃ := lt_max_of_lt_right one_pos
  set ω := min (η * m) (η * m / 2 / (Θ₃ * (2 * S + 1)))
  have hω : 0 < ω := by positivity
  set e := η * (Θ v₀ * (K v₀ - y v₀) / 2) with he
  have he0 : 0 < e := by
    have := sub_pos.2 (h.y_lt v₀ (hI0 hv₀))
    have := h.rate_pos v₀ (hI0 hv₀)
    positivity
  obtain ⟨r₁, hr₁, H₁⟩ := block_modulus hCc hfc hω
  obtain ⟨r₂, hr₂, H₂⟩ := block_modulus hIc hψc he0
  obtain ⟨r₃, hr₃, H₃⟩ := block_modulus hIc hKc hη
  set ρ := min (1 / 3) (min r₁ (min r₂ r₃) / 3) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 / 3 := min_le_left _ _
  have hρ2 : 3 * ρ ≤ min r₁ (min r₂ r₃) := by
    have : ρ ≤ min r₁ (min r₂ r₃) / 3 := min_le_right _ _
    linarith
  have hρ₁ : 3 * ρ ≤ r₁ := hρ2.trans (min_le_left _ _)
  have hρ₂ : 3 * ρ ≤ r₂ := hρ2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ₃ : 3 * ρ ≤ r₃ := hρ2.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨m, ω, ρ, hη, hη1, hm, ?_, hω.le, min_le_left _ _, hρ, hρ1,
    (le_abs_self R).trans (le_max_left _ _), hS0, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : m ≤ 1 := min_le_right _ _
    nlinarith
  · intro v hv
    have h1 := (abs_le.1 (hS₁ v hv)).1
    have h2 : S₁ ≤ S := (le_max_left _ _).trans (le_max_right _ _)
    linarith
  · intro v hv
    exact (abs_le.1 (hS₂ v hv)).2.trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro v hv u hu
    have hu' := abs_le.1 hu
    exact (min_le_left _ _).trans
      (hmin (show ((v, u) : ℝ × ℝ) ∈ C from ⟨hv, by constructor <;> linarith⟩))
  · intro v hv u
    have hv0 : 0 < v := hI0 hv
    have h1 : Real.pi * a ≤ 2 * Real.pi * v := by nlinarith [Real.pi_pos, hv.1]
    calc logDensity v u ≤ (√(2 * Real.pi * v))⁻¹ * 1 := by
          unfold logDensity
          gcongr
          exact Real.exp_le_one_iff.2 (by
            rw [neg_div]; exact neg_nonpos.2 (by positivity))
      _ ≤ _ := by
          rw [mul_one]
          exact inv_anti₀ (by positivity) (Real.sqrt_le_sqrt h1)
  · intro v hv
    have h1 : Θ v ≤ Θ₃ := ((le_abs_self _).trans (hΘ₂ v hv)).trans (le_max_left _ _)
    have h2 : ω ≤ η * m / 2 / (Θ₃ * (2 * S + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    calc Θ v * (ω * (2 * S + 1)) ≤ Θ₃ * (ω * (2 * S + 1)) := by gcongr
      _ = ω * (Θ₃ * (2 * S + 1)) := by ring
      _ ≤ _ := h2
  · intro v hv v' hv' hvv u u' hu huu
    have hu' := abs_le.1 hu
    have huu' := abs_le.1 huu
    refine H₁ (v, u) ⟨hv, by constructor <;> linarith⟩
      (v', u') ⟨hv', by constructor <;> linarith⟩ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le (hvv.trans hρ₁) (huu.trans (by linarith))
  · intro v hv v' hv' hvv
    have h1 := H₂ v hv v' hv' (by rw [Real.dist_eq]; exact hvv.trans hρ₂)
    have h2 : Θ v₀ * (K v₀ - y v₀) / 2 ≤ Θ v' * (K v' - y v') / 2 := hψmin hv'
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    linarith
  · intro v hv v' hv' hvv
    have h1 := H₃ v hv v' hv' (by rw [Real.dist_eq]; exact hvv.trans hρ₃)
    linarith

/-! ### Blocks of steps -/

/-- The first step of the block of `L` steps that contains the step `n`, counted from `n₀`. -/
def blockStart (n₀ L n : ℕ) : ℕ := n₀ + L * ((n - n₀) / L)

/-- The steps at whose end the excursions are stopped: those outside `[n₀, N - 1)` and the last step
of each block. -/
def IsBlockEnd (n₀ L N n : ℕ) : Prop := n < n₀ ∨ N ≤ n + 1 ∨ L ∣ n + 1 - n₀

theorem blockStart_le {n₀ L n : ℕ} (hn : n₀ ≤ n) : blockStart n₀ L n ≤ n := by
  have := Nat.mul_div_le (n - n₀) L
  unfold blockStart; omega

theorem lt_blockStart_add {n₀ L n : ℕ} (hL : 0 < L) : n < blockStart n₀ L n + L := by
  have := Nat.lt_mul_div_succ (n - n₀) hL
  unfold blockStart; rw [Nat.mul_add, Nat.mul_one] at this; omega

theorem blockStart_succ {n₀ L n : ℕ} (hn : n₀ ≤ n) (h : ¬ L ∣ n + 1 - n₀) :
    blockStart n₀ L (n + 1) = blockStart n₀ L n := by
  have h1 : n + 1 - n₀ = (n - n₀) + 1 := by omega
  rw [h1] at h
  unfold blockStart
  rw [h1, Nat.succ_div_of_not_dvd h]

open Classical in
/-- Bounds how often the excursions are charged for being stopped at the end of a block. -/
theorem card_blockEnd {n₀ L N : ℕ} (hL : 0 < L) :
    (((Finset.Ico n₀ N).filter (IsBlockEnd n₀ L N)).card : ℝ) ≤ (N : ℝ) / L + 1 := by
  have hsub : (Finset.Ico n₀ N).filter (IsBlockEnd n₀ L N) ⊆
      insert (N - 1) ((Finset.Icc 1 (N / L)).image fun j => n₀ + L * j - 1) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ico, IsBlockEnd] at hn
    obtain ⟨⟨h1, h2⟩, h3 | h3 | ⟨j, hj⟩⟩ := hn
    · omega
    · exact Finset.mem_insert.2 (Or.inl (by omega))
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_Icc.2 ⟨?_, ?_⟩, by omega⟩)
      · rcases Nat.eq_zero_or_pos j with rfl | h
        · omega
        · exact h
      · rw [Nat.le_div_iff_mul_le hL, mul_comm]; omega
  have h1 : ((Finset.Ico n₀ N).filter (IsBlockEnd n₀ L N)).card ≤ N / L + 1 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have := Finset.card_image_le (s := Finset.Icc 1 (N / L)) (f := fun j => n₀ + L * j - 1)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact Nat.add_le_add_right this 1
  calc _ ≤ ((N / L + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := by push_cast; gcongr; exact Nat.cast_div_le

end AmericanCallFullSurfaceMinimaxFactor
