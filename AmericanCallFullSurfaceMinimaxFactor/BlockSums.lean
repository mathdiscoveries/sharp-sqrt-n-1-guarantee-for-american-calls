/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.LatticeLaw
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lattice sums against the density of the log price

One step of the lattice walk is compared with the diffusion of the price. The file has two main
results. `block_budget_step` turns the budget inequality of a strike curve into the discrete budget
of `WalkInput` at one step. `block_error_step` bounds the sum in `walkError` at one step that is not
the last one of its block. Both are stated for numbers and functions with the needed estimates as
hypotheses. `Blocks.lean` chooses the constants and checks these hypotheses.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Reduces questions on the density of the log price to Mathlib's normal density. -/
theorem block_logDensity_eq {v : ℝ} (hv : 0 < v) :
    logDensity v = gaussianPDFReal (-(v / 2)) v.toNNReal := by
  ext u
  simp only [logDensity, gaussianPDFReal, Real.coe_toNNReal v hv.le, sub_neg_eq_add]

theorem block_logDensity_pos {v : ℝ} (hv : 0 < v) (u : ℝ) : 0 < logDensity v u := by
  unfold logDensity; positivity

theorem block_integrable {v : ℝ} (hv : 0 < v) : Integrable (logDensity v) := by
  rw [block_logDensity_eq hv]; exact integrable_gaussianPDFReal _ _

/-- The excursion weights of one step have a bounded sum because of this bound. -/
theorem block_tail_le_one {v : ℝ} (hv : 0 < v) (A : ℝ) : ∫ r in Ioi A, logDensity v r ≤ 1 := by
  have h1 : ∫ r, logDensity v r = 1 := by
    rw [block_logDensity_eq hv]
    exact integral_gaussianPDFReal_eq_one _ (by simpa using hv)
  rw [← h1]
  exact setIntegral_le_integral (block_integrable hv)
    (Filter.Eventually.of_forall fun u => (block_logDensity_pos hv u).le)

/-- Joint continuity of the density, for the moduli of continuity on compact sets. -/
theorem block_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => logDensity p.1 p.2) (Ioi 0 ×ˢ univ) := by
  unfold logDensity
  refine ContinuousOn.mul (ContinuousOn.inv₀ (by fun_prop) ?_) (ContinuousOn.rexp ?_)
  · rintro ⟨v, u⟩ ⟨hv, -⟩
    have : (0 : ℝ) < v := hv
    positivity
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    rintro ⟨v, u⟩ ⟨hv, -⟩
    have : (0 : ℝ) < v := hv
    positivity

/-- The Riemann sum over consecutive lattice points is at most the integral over `(A, ∞)`, where
`A` is at or before the first point, plus the oscillation bound `ω` times the length `δ * M`. -/
theorem block_riemann {f : ℝ → ℝ} (hf : Integrable f) (hf0 : ∀ u, 0 ≤ f u) {δ ω : ℝ} (hδ : 0 < δ)
    (i : ℤ) (M : ℕ) (hω : ∀ x ∈ Finset.Ico i (i + M), ∀ r, x * δ ≤ r → r ≤ (x + 1) * δ →
      f (x * δ) ≤ f r + ω) {A : ℝ} (hA : A ≤ i * δ) :
    ∑ x ∈ Finset.Ico i (i + M), δ * f (x * δ) ≤ (∫ r in Ioi A, f r) + ω * δ * M := by
  have key : ∑ x ∈ Finset.Ico i (i + M), δ * f (x * δ) ≤
      (∫ r in (i * δ)..((i + M) * δ), f r) + ω * δ * M := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hins : Finset.Ico i (i + (M + 1 : ℕ)) = insert (i + M : ℤ) (Finset.Ico i (i + M)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
      rw [hins, Finset.sum_insert (by simp)]
      have h1 := ih fun x hx => hω x (by rw [hins]; exact Finset.mem_insert_of_mem hx)
      have h2 := hω (i + M) (by rw [hins]; exact Finset.mem_insert_self _ _)
      push_cast at h2 ⊢
      have h3 : δ * f ((i + M) * δ) ≤ (∫ r in ((i + M) * δ)..((i + (M + 1)) * δ), f r) + ω * δ := by
        have hle : ((i : ℝ) + M) * δ ≤ (i + (M + 1)) * δ := by nlinarith
        have := intervalIntegral.integral_mono_on (μ := volume) hle
          (intervalIntegrable_const (c := f ((i + M) * δ) - ω)) hf.intervalIntegrable
          fun r hr => by
            have := h2 r hr.1 (by convert hr.2 using 2; ring)
            linarith
        rw [intervalIntegral.integral_const, smul_eq_mul] at this
        nlinarith
      have h4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hf.intervalIntegrable (a := i * δ) (b := (i + M) * δ))
        (hf.intervalIntegrable (a := (i + M) * δ) (b := (i + (M + 1)) * δ))
      rw [← h4]
      linarith
  refine key.trans (add_le_add ?_ le_rfl)
  have hle : (i : ℝ) * δ ≤ (i + M) * δ := by
    have : (0 : ℝ) ≤ M := M.cast_nonneg
    nlinarith
  rw [intervalIntegral.integral_of_le hle]
  exact setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall fun r hr => lt_of_le_of_lt hA hr.1)

/-- The stopped excursions at the end of a block cost at most this mass times the strike. -/
theorem block_move_le {ϖ δ : ℝ} (h0 : 0 < ϖ) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) :
    upProb ϖ δ + downProb ϖ δ ≤ 2 * ϖ := by
  have hc1 := Real.one_le_cosh (δ / 2)
  have hc : Real.cosh (δ / 2) ≤ 2 := by
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    have h3 : Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(δ / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [Real.cosh_eq]; norm_num at h2; linarith
  rw [upProb_add_downProb, stepNorm, inv_mul_eq_div, div_mul_eq_mul_div,
    div_le_iff₀ (stepNorm_den_pos h0.le)]
  nlinarith [mul_pos h0 h0]

/-- **The discrete budget at one step.** The block starts at variance time `v'`, where the curve has
strike `K'`, lower end `y'` and rate `r'`, and `v` is the variance time of the step. -/
theorem block_budget_step {δ ϖ η m ω S y' K' r' κ p v' v : ℝ} {q : ℤ → ℝ} {R : ℤ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hϖ : 0 < ϖ) (hp : ϖ ≤ p)
    (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hm : 0 < m)
    (hv' : 0 < v') (hω : 0 ≤ ω) (hy : 0 < y') (hyK : y' < K') (hr : 0 < r') (hκ : K' ≤ κ)
    (hyS : -S ≤ Real.log y') (hR : R * δ ≤ S) (hS : 0 ≤ S)
    (hbud : ∀ u, (1 - y' * Real.exp (-u)) * r' *
      ∫ r in Ioi (max u (Real.log K')), logDensity v' r ≤ logDensity v' u)
    (hosc : ∀ u u', |u| ≤ S → |u - u'| ≤ δ → logDensity v' u ≤ logDensity v' u' + ω)
    (hosc' : ∀ u, |u| ≤ S → logDensity v' u ≤ logDensity v u + η * m)
    (hlow : ∀ u, |u| ≤ S → m ≤ logDensity v' u)
    (hsmall : r' * (ω * (2 * S + 1) + 2 * δ) ≤ η * m) (hq0 : ∀ i, 0 ≤ q i)
    (hq : ∀ i : ℤ, |i * δ| ≤ S → δ * (logDensity v (i * δ) - η * m) ≤ q i)
    (i : ℤ) (hi : ⌊Real.log y' / δ⌋ < i) :
    (1 - Real.exp (⌊Real.log y' / δ⌋ * δ) / Real.exp (i * δ)) *
      ∑ x ∈ Finset.Icc i R, (if κ ≤ Real.exp (x * δ) then
        (1 - 4 * η) * ϖ * δ ^ 2 * r' * logDensity v' (x * δ) else 0) ≤ p * q i := by
  classical
  have hK : 0 < K' := hy.trans hyK
  have hpq : 0 ≤ p * q i := mul_nonneg (hϖ.le.trans hp) (hq0 i)
  rcases lt_or_ge R i with hRi | hiR
  · rw [Finset.Icc_eq_empty (by simpa using hRi)]; simpa using hpq
  have hiy : Real.log y' < i * δ := by
    have := Int.floor_lt.1 hi
    rwa [div_lt_iff₀ hδ] at this
  have hiS : (i : ℝ) * δ ≤ S := le_trans (by gcongr) hR
  have hiabs : |(i : ℝ) * δ| ≤ S := abs_le.2 ⟨by linarith, hiS⟩
  -- the first lattice point that carries weight
  set i' : ℤ := max i ⌈Real.log κ / δ⌉ with hi'
  have hκ0 : 0 < κ := hK.trans_le hκ
  have hi'κ : Real.log κ ≤ i' * δ := by
    rw [← div_le_iff₀ hδ]
    exact (Int.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hi'i : (i : ℝ) * δ ≤ i' * δ := by
    have : (i : ℝ) ≤ i' := by exact_mod_cast le_max_left _ _
    gcongr
  have hA : max ((i : ℝ) * δ) (Real.log K') ≤ i' * δ :=
    max_le hi'i ((Real.log_le_log hK hκ).trans hi'κ)
  set w := (1 - 4 * η) * ϖ * δ ^ 2 * r'
  have hw : 0 ≤ (1 - 4 * η) := by linarith
  set I := ∫ r in Ioi (max ((i : ℝ) * δ) (Real.log K')), logDensity v' r
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi
    fun u _ => (block_logDensity_pos hv' u).le
  have hI1 : I ≤ 1 := block_tail_le_one hv' _
  have hsum : ∑ x ∈ Finset.Icc i R,
      (if κ ≤ Real.exp (x * δ) then w * logDensity v' (x * δ) else 0) ≤
      (1 - 4 * η) * ϖ * δ * r' * (I + ω * (2 * S + 1)) := by
    rw [← Finset.sum_filter]
    set M : ℕ := (R + 1 - i').toNat with hM
    have hsub : (Finset.Icc i R).filter (fun x : ℤ => κ ≤ Real.exp (x * δ)) ⊆
        Finset.Ico i' (i' + M) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      have h1 : ⌈Real.log κ / δ⌉ ≤ x := by
        rw [Int.ceil_le, div_le_iff₀ hδ]
        exact (Real.log_le_iff_le_exp hκ0).2 hx.2
      rw [Finset.mem_Ico]; omega
    have hxR : ∀ x ∈ Finset.Ico i' (i' + M), |(x : ℝ) * δ| ≤ S := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      have h1 : (x : ℝ) ≤ R := by exact_mod_cast (by omega : x ≤ R)
      have h2 : (i : ℝ) ≤ x := by exact_mod_cast (le_max_left _ _).trans hx.1
      have h3 : (x : ℝ) * δ ≤ R * δ := by gcongr
      have h4 : (i : ℝ) * δ ≤ x * δ := by gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hMδ : δ * M ≤ 2 * S + 1 := by
      rcases le_or_gt (R + 1 - i') 0 with h | h
      · have : M = 0 := by omega
        rw [this]; push_cast; linarith
      · have h1 : (M : ℝ) = R + 1 - i' := by
          have : (M : ℤ) = R + 1 - i' := by omega
          exact_mod_cast this
        rw [h1]
        nlinarith
    have h5 := block_riemann (block_integrable hv')
      (fun u => (block_logDensity_pos hv' u).le) hδ i' M
      (ω := ω) (fun x hx r h1 h2 => hosc _ _ (hxR x hx) (by
        rw [abs_sub_comm, abs_le]; constructor <;> nlinarith)) hA
    calc ∑ x ∈ (Finset.Icc i R).filter (fun x : ℤ => κ ≤ Real.exp (x * δ)),
          w * logDensity v' (x * δ)
        ≤ ∑ x ∈ Finset.Ico i' (i' + M), w * logDensity v' (x * δ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ =>
            mul_nonneg (by positivity) (block_logDensity_pos hv' _).le
      _ = (1 - 4 * η) * ϖ * δ * r' * ∑ x ∈ Finset.Ico i' (i' + M), δ * logDensity v' (x * δ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
          have : ω * δ * M ≤ ω * (2 * S + 1) := by rw [mul_assoc]; gcongr
          linarith
  -- the factor from the lower end
  set zl := Real.exp (⌊Real.log y' / δ⌋ * δ)
  have hzl : y' * (1 - δ) ≤ zl := by
    have h1 : Real.log y' - δ ≤ ⌊Real.log y' / δ⌋ * δ := by
      have := (Int.lt_floor_add_one (Real.log y' / δ)).le
      rw [div_le_iff₀ hδ] at this; linarith
    calc y' * (1 - δ) ≤ y' * Real.exp (-δ) := by
          gcongr; linarith [Real.add_one_le_exp (-δ)]
      _ = Real.exp (Real.log y' - δ) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hy]
      _ ≤ zl := Real.exp_le_exp.2 h1
  have hzl' : zl ≤ y' := by
    rw [← Real.exp_log hy]
    refine Real.exp_le_exp.2 ?_
    have := Int.floor_le (Real.log y' / δ)
    rwa [le_div_iff₀ hδ] at this
  have hzi : y' < Real.exp (i * δ) := (Real.log_lt_iff_lt_exp hy).1 hiy
  have hfac0 : 0 ≤ 1 - zl / Real.exp (i * δ) := by
    rw [sub_nonneg, div_le_one (Real.exp_pos _)]; linarith
  have hfac1 : 1 - zl / Real.exp (i * δ) ≤ 1 := by
    have : 0 ≤ zl / Real.exp (i * δ) := by positivity
    linarith
  have hfac : 1 - zl / Real.exp (i * δ) ≤ (1 - y' * Real.exp (-(i * δ))) + δ := by
    have h1 : y' * Real.exp (-(i * δ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact hzi.le
    have h2 : y' * Real.exp (-(i * δ)) * (1 - δ) ≤ zl / Real.exp (i * δ) := by
      rw [div_eq_mul_inv, ← Real.exp_neg]
      nlinarith [Real.exp_pos (-(i * δ))]
    nlinarith
  have hb := hbud (i * δ)
  have hf1 := hosc' _ hiabs
  have hf2 := hlow _ hiabs
  have hq1 := hq i hiabs
  set f' := logDensity v' (i * δ)
  set f := logDensity v (i * δ)
  set φ := 1 - zl / Real.exp (i * δ)
  have h6 : φ * r' * (I + ω * (2 * S + 1)) ≤ f' + η * m := by
    have e1 : φ * (r' * I) ≤ ((1 - y' * Real.exp (-(i * δ))) + δ) * (r' * I) := by gcongr
    have e2 : φ * (r' * (ω * (2 * S + 1))) ≤ 1 * (r' * (ω * (2 * S + 1))) := by gcongr
    have e3 : δ * (r' * I) ≤ δ * (r' * 1) := by gcongr
    calc φ * r' * (I + ω * (2 * S + 1)) = φ * (r' * I) + φ * (r' * (ω * (2 * S + 1))) := by ring
      _ ≤ (1 - y' * Real.exp (-(i * δ)) + δ) * (r' * I) + 1 * (r' * (ω * (2 * S + 1))) :=
          add_le_add e1 e2
      _ = (1 - y' * Real.exp (-(i * δ))) * r' * I + δ * (r' * I) + r' * (ω * (2 * S + 1)) := by ring
      _ ≤ f' + δ * (r' * 1) + r' * (ω * (2 * S + 1)) := by gcongr
      _ ≤ f' + r' * (ω * (2 * S + 1) + 2 * δ) := by linarith [mul_pos hr hδ]
      _ ≤ _ := by gcongr
  have h7 : (1 - 4 * η) * (f' + η * m) ≤ f - η * m := by
    have e1 := mul_le_mul_of_nonneg_left hf2 hη.le
    have e2 := mul_nonneg hη.le (mul_pos hη hm).le
    linarith [mul_pos hη hm]
  calc φ * ∑ x ∈ Finset.Icc i R, (if κ ≤ Real.exp (x * δ) then w * logDensity v' (x * δ) else 0)
      ≤ φ * ((1 - 4 * η) * ϖ * δ * r' * (I + ω * (2 * S + 1))) := by gcongr
    _ = ϖ * δ * ((1 - 4 * η) * (φ * r' * (I + ω * (2 * S + 1)))) := by ring
    _ ≤ ϖ * δ * ((1 - 4 * η) * (f' + η * m)) := by gcongr
    _ ≤ ϖ * δ * (f - η * m) := by gcongr
    _ = ϖ * (δ * (f - η * m)) := by ring
    _ ≤ ϖ * q i := by gcongr
    _ ≤ p * q i := by gcongr; exact hq0 i

/-- **The error of one step.** At a step that is not the last one of its block, the gain of the
excursions pays for the rise of the strike from `k₀` to `k₁`, up to a small part of that rise. The
constant collects the slack `η` of the weights, the lattice points between `k₀` and the strike `κ`
at the end of the block, and the points above `exp R`. -/
theorem block_error_step {δ ϖ η m S y' K' r' κ v' v zl k₀ k₁ F R : ℝ} {q : ℤ → ℝ} (J : Finset ℤ)
    (hδ : 0 < δ) (hδη : δ ≤ η) (hϖ : 0 < ϖ) (hη1 : η ≤ 1 / 8)
    (hv' : 0 < v') (hyK : y' < K') (hr : 0 < r') (hzl : zl ≤ y') (hk : k₀ ≤ k₁) (hk0 : K' ≤ k₀)
    (hK : 0 < K') (hkκ : k₁ ≤ κ) (hRS : R ≤ S) (hκS : Real.log κ ≤ S) (hk0S : -S ≤ Real.log k₀)
    (hκη : Real.log κ - Real.log k₀ ≤ η)
    (hinc : k₁ - k₀ ≤ (1 + η) * (ϖ * δ ^ 2) * (r' * (K' - y') / 2))
    (hosc : ∀ u, |u| ≤ S → logDensity v u ≤ logDensity v' u + η * m)
    (hlow : ∀ u, |u| ≤ S → m ≤ logDensity v' u) (hF : ∀ u, logDensity v u ≤ F) (hF0 : 0 ≤ F)
    (hηm : η * m ≤ 1) (hth : (1 - η) * (δ / 2) ≤ Real.tanh (δ / 2)) (hq0 : ∀ i, 0 ≤ q i)
    (hq : ∀ i : ℤ, |i * δ| ≤ S → q i ≤ δ * (logDensity v (i * δ) + η * m))
    (hq1 : ∑ i ∈ J, q i ≤ 1) (hq2 : ∑ i ∈ J, Real.exp (i * δ) * q i ≤ 1) :
    (∑ i ∈ J, if k₀ < Real.exp (i * δ) then
      max (q i * (k₁ - k₀) - (if κ ≤ Real.exp (i * δ) ∧ i ≤ ⌊R / δ⌋ then
        (1 - 4 * η) * ϖ * δ ^ 2 * r' * logDensity v' (i * δ) else 0) * (k₁ - zl) *
          Real.tanh (δ / 2)) 0 else 0) ≤
      (8 * η + 2 * (F + 1) * η + Real.exp (-R)) * (k₁ - k₀) := by
  classical
  have hη : 0 < η := hδ.trans_le hδη
  have hΔ : 0 ≤ k₁ - k₀ := sub_nonneg.2 hk
  have hk00 : 0 < k₀ := hK.trans_le hk0
  have hκ0 : 0 < κ := hk00.trans_le (hk.trans hkκ)
  have hkz : 0 ≤ k₁ - zl := by linarith
  have hth0 : 0 ≤ Real.tanh (δ / 2) :=
    le_trans (mul_nonneg (by linarith) (by positivity)) hth
  have hpt : ∀ i ∈ J, (if k₀ < Real.exp (i * δ) then
      max (q i * (k₁ - k₀) - (if κ ≤ Real.exp (i * δ) ∧ i ≤ ⌊R / δ⌋ then
        (1 - 4 * η) * ϖ * δ ^ 2 * r' * logDensity v' (i * δ) else 0) * (k₁ - zl) *
          Real.tanh (δ / 2)) 0 else 0) ≤
      (8 * η * q i + (if k₀ < Real.exp (i * δ) ∧ Real.exp (i * δ) < κ then q i else 0) +
        Real.exp (-R) * (Real.exp (i * δ) * q i)) * (k₁ - k₀) := by
    intro i _
    have hqi := hq0 i
    have hA : 0 ≤ 8 * η * q i := by positivity
    have hB : 0 ≤ (if k₀ < Real.exp (i * δ) ∧ Real.exp (i * δ) < κ then q i else 0) := by
      split_ifs <;> simp [hqi]
    have hC : 0 ≤ Real.exp (-R) * (Real.exp (i * δ) * q i) := by positivity
    have hrhs := mul_nonneg (add_nonneg (add_nonneg hA hB) hC) hΔ
    by_cases h1 : k₀ < Real.exp (i * δ)
    swap
    · rw [ite_eq_right h1]; exact hrhs
    rw [ite_eq_left h1]
    refine max_le ?_ hrhs
    by_cases h2 : Real.exp (i * δ) < κ
    · rw [ite_eq_right (fun h => absurd h.1 (not_le.2 h2)), ite_eq_left ⟨h1, h2⟩]
      nlinarith [mul_nonneg hA hΔ, mul_nonneg hC hΔ]
    rw [not_lt] at h2
    by_cases h3 : i ≤ ⌊R / δ⌋
    swap
    · rw [ite_eq_right (fun h => absurd h.2 h3)]
      have h4 : R < i * δ := by
        rw [not_le] at h3
        have := Int.floor_lt.1 h3
        rwa [div_lt_iff₀ hδ] at this
      have h5 : 1 ≤ Real.exp (-R) * Real.exp (i * δ) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      have h6 : q i ≤ Real.exp (-R) * (Real.exp (i * δ) * q i) := by
        rw [← mul_assoc]; exact le_mul_of_one_le_left hqi h5
      have h7 := mul_le_mul_of_nonneg_right h6 hΔ
      nlinarith [mul_nonneg hA hΔ, mul_nonneg hB hΔ]
    rw [ite_eq_left ⟨h2, h3⟩]
    have hiS : |(i : ℝ) * δ| ≤ S := by
      have h4 : (i : ℝ) * δ ≤ R := by
        have := Int.le_floor.1 h3
        rwa [le_div_iff₀ hδ] at this
      have h5 := (Real.log_lt_iff_lt_exp hk00).2 h1
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hf0 := block_logDensity_pos hv' (i * δ)
    have h4 := hq i hiS
    have h5 := hosc _ hiS
    have h6 := hlow _ hiS
    set f' := logDensity v' (i * δ)
    set f := logDensity v (i * δ)
    set ψ := r' * (K' - y') / 2 with hψ
    have hψ0 : 0 ≤ ψ := by have := sub_pos.2 hyK; positivity
    have h7 : q i ≤ δ * ((1 + 2 * η) * f') := by
      have e1 := mul_le_mul_of_nonneg_left h6 hη.le
      exact h4.trans (by gcongr; linarith)
    set H := δ * (ϖ * δ ^ 2) * ψ * f' with hH
    have hH0 : 0 ≤ H := by positivity
    have h8 : q i * (k₁ - k₀) ≤ (1 + 2 * η) * (1 + η) * H := by
      calc q i * (k₁ - k₀) ≤ δ * ((1 + 2 * η) * f') * ((1 + η) * (ϖ * δ ^ 2) * ψ) := by gcongr
        _ = _ := by rw [hH]; ring
    have h9 : (1 - 4 * η) * (1 - η) * H ≤
        (1 - 4 * η) * ϖ * δ ^ 2 * r' * f' * (k₁ - zl) * Real.tanh (δ / 2) := by
      have e1 : 0 ≤ 1 - 4 * η := by linarith
      have e2 : 0 ≤ 1 - η := by linarith
      have e3 : K' - y' ≤ k₁ - zl := by linarith
      have e4 : 0 ≤ K' - y' := by linarith
      calc (1 - 4 * η) * (1 - η) * H =
          (1 - 4 * η) * ϖ * δ ^ 2 * r' * f' * (K' - y') * ((1 - η) * (δ / 2)) := by
            rw [hH, hψ]; ring
        _ ≤ _ := by gcongr
    have h10 : (1 - 8 * η) * (q i * (k₁ - k₀)) ≤ (1 - 4 * η) * (1 - η) * H := by
      have e1 : (1 - 8 * η) * (q i * (k₁ - k₀)) ≤ (1 - 8 * η) * ((1 + 2 * η) * (1 + η) * H) :=
        mul_le_mul_of_nonneg_left h8 (by linarith)
      have e2 : (1 - 8 * η) * ((1 + 2 * η) * (1 + η)) ≤ (1 - 4 * η) * (1 - η) := by
        have e3 : 0 ≤ η ^ 2 * (26 + 16 * η) := by positivity
        linarith
      have e4 := mul_le_mul_of_nonneg_right e2 hH0
      linarith
    have e5 := mul_nonneg hB hΔ
    have e6 := mul_nonneg hC hΔ
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hΔ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmid : ∑ i ∈ J, (if k₀ < Real.exp (i * δ) ∧ Real.exp (i * δ) < κ then q i else 0) ≤
      2 * (F + 1) * η := by
    rw [← Finset.sum_filter]
    set A := Real.log k₀ / δ with hAdef
    set B := Real.log κ / δ with hBdef
    have hsub : J.filter (fun i : ℤ => k₀ < Real.exp (i * δ) ∧ Real.exp (i * δ) < κ) ⊆
        Finset.Ioo ⌊A⌋ ⌈B⌉ := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      rw [Finset.mem_Ioo]
      refine ⟨Int.floor_lt.2 ?_, Int.lt_ceil.2 ?_⟩
      · rw [hAdef, div_lt_iff₀ hδ]; exact (Real.log_lt_iff_lt_exp hk00).2 hi.2.1
      · rw [hBdef, lt_div_iff₀ hδ]; exact (Real.lt_log_iff_exp_lt hκ0).2 hi.2.2
    have hAB : A ≤ B := by
      rw [hAdef, hBdef]; gcongr; exact hk.trans hkκ
    have hcard : ((J.filter (fun i : ℤ => k₀ < Real.exp (i * δ) ∧ Real.exp (i * δ) < κ)).card : ℝ) ≤
        B - A + 1 := by
      have h1 : ((Finset.Ioo ⌊A⌋ ⌈B⌉).card : ℝ) ≤ B - A + 1 := by
        rw [Int.card_Ioo]
        have h2 := Int.ceil_lt_add_one B
        have h3 := Int.lt_floor_add_one A
        rcases le_or_gt (⌈B⌉ - ⌊A⌋ - 1) 0 with h | h
        · rw [Int.toNat_of_nonpos h]; push_cast; linarith
        · have : (((⌈B⌉ - ⌊A⌋ - 1).toNat : ℤ) : ℝ) = ((⌈B⌉ - ⌊A⌋ - 1 : ℤ) : ℝ) := by
            rw [Int.toNat_of_nonneg h.le]
          rw [Int.cast_natCast] at this
          rw [this]; push_cast; linarith
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) h1
    have hterm : ∀ i ∈ J.filter (fun i : ℤ => k₀ < Real.exp (i * δ) ∧ Real.exp (i * δ) < κ),
        q i ≤ δ * (F + 1) := by
      intro i hi
      simp only [Finset.mem_filter] at hi
      have h1 := (Real.log_lt_iff_lt_exp hk00).2 hi.2.1
      have h2 := (Real.lt_log_iff_exp_lt hκ0).2 hi.2.2
      refine (hq i (abs_le.2 ⟨by linarith, by linarith⟩)).trans ?_
      gcongr
      exact hF _
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    calc _ ≤ (B - A + 1) * (δ * (F + 1)) := by gcongr
      _ = ((Real.log κ - Real.log k₀) + δ) * (F + 1) := by
          rw [hAdef, hBdef]; field_simp
      _ ≤ (η + η) * (F + 1) := by gcongr
      _ = _ := by ring
  have h1 : 8 * η * ∑ i ∈ J, q i ≤ 8 * η * 1 := by gcongr
  have h2 : Real.exp (-R) * ∑ i ∈ J, Real.exp (i * δ) * q i ≤ Real.exp (-R) * 1 := by gcongr
  linarith

end AmericanCallFullSurfaceMinimaxFactor
