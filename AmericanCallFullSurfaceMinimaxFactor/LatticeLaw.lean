/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Elementary facts about the lattice walk

The probabilities of a move are positive for `0 < ϖ`, and that of no move is nonnegative if also
`ϖ ≤ 1`. The three add up to one, and one step does not change the mean of `exp (i * δ)`. The law
after `n` steps is nonnegative and vanishes outside `[-n, n]`. Its generating function is the
`n`-th power of the generating function of one step; so the law has total mass one, and the mean
of `exp (i * δ)` is one.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open Finset

variable {ϖ δ : ℝ}

/-- The denominator of `stepNorm` is positive, so `stepNorm` can be cleared from fractions. -/
theorem stepNorm_den_pos (h0 : 0 ≤ ϖ) : 0 < 1 - ϖ + ϖ * Real.cosh (δ / 2) := by
  nlinarith [Real.one_le_cosh (δ / 2), mul_le_mul_of_nonneg_left (Real.one_le_cosh (δ / 2)) h0]

theorem stepNorm_pos (h0 : 0 ≤ ϖ) : 0 < stepNorm ϖ δ := inv_pos.2 (stepNorm_den_pos h0)

theorem upProb_pos (h0 : 0 < ϖ) : 0 < upProb ϖ δ := by
  have := stepNorm_pos (δ := δ) h0.le
  unfold upProb; positivity

theorem downProb_pos (h0 : 0 < ϖ) : 0 < downProb ϖ δ := by
  have := stepNorm_pos (δ := δ) h0.le
  unfold downProb; positivity

theorem stayProb_nonneg (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) : 0 ≤ stayProb ϖ δ :=
  mul_nonneg (stepNorm_pos h0).le (sub_nonneg.2 h1)

/-- The rate of movement, used to compare it with the budget of the excursions. -/
theorem upProb_add_downProb : upProb ϖ δ + downProb ϖ δ = stepNorm ϖ δ * ϖ * Real.cosh (δ / 2) := by
  rw [upProb, downProb, Real.cosh_eq]; ring

theorem upProb_add_stayProb_add_downProb (h0 : 0 ≤ ϖ) :
    upProb ϖ δ + stayProb ϖ δ + downProb ϖ δ = 1 := by
  have h : stepNorm ϖ δ * (1 - ϖ + ϖ * Real.cosh (δ / 2)) = 1 :=
    inv_mul_cancel₀ (stepNorm_den_pos h0).ne'
  have := upProb_add_downProb (ϖ := ϖ) (δ := δ)
  rw [stayProb]; linear_combination h + this

/-- One step does not change the mean of `exp (i * δ)`. -/
theorem upProb_mul_add_downProb_mul (ϖ δ : ℝ) :
    upProb ϖ δ * (Real.exp δ - 1) + downProb ϖ δ * (Real.exp (-δ) - 1) = 0 := by
  have e1 : Real.exp δ = Real.exp (δ / 2) * Real.exp (δ / 2) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-δ) = Real.exp (-(δ / 2)) * Real.exp (-(δ / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (δ / 2) * Real.exp (-(δ / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [upProb, downProb, e1, e2]
  linear_combination stepNorm ϖ δ * ϖ / 2 * (Real.exp (δ / 2) + Real.exp (-(δ / 2))) * e3

/-- The same identity in the form used by generating functions. -/
theorem upProb_exp_add (h0 : 0 ≤ ϖ) :
    upProb ϖ δ * Real.exp δ + stayProb ϖ δ + downProb ϖ δ * (Real.exp δ)⁻¹ = 1 := by
  rw [← Real.exp_neg]
  linear_combination upProb_mul_add_downProb_mul ϖ δ + upProb_add_stayProb_add_downProb (δ := δ) h0

/-- The diffusion moves at least at the rate `ϖ`; the excursions are paid from this. -/
theorem le_upProb_add_downProb (h0 : 0 ≤ ϖ) (h1 : ϖ ≤ 1) : ϖ ≤ upProb ϖ δ + downProb ϖ δ := by
  rw [upProb_add_downProb, stepNorm, inv_mul_eq_div, div_mul_eq_mul_div,
    le_div_iff₀ (stepNorm_den_pos h0)]
  refine mul_le_mul_of_nonneg_left ?_ h0
  nlinarith [Real.one_le_cosh (δ / 2)]

/-- For a small mesh and laziness, at most half of the mass moves in one step. -/
theorem upProb_add_downProb_le_half (h0 : 0 < ϖ) (h1 : ϖ ≤ 1 / 4) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) :
    upProb ϖ δ + downProb ϖ δ ≤ 1 / 2 := by
  have hc : Real.cosh (δ / 2) ≤ 2 := by
    have h2 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
    have h3 : Real.exp (δ / 2) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(δ / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [Real.cosh_eq]; norm_num at h2; linarith
  rw [upProb_add_downProb, stepNorm, inv_mul_eq_div, div_mul_eq_mul_div,
    div_le_iff₀ (stepNorm_den_pos h0.le)]
  nlinarith

theorem latticeLaw_nonneg (h0 : 0 < ϖ) (h1 : ϖ ≤ 1) (n : ℕ) (i : ℤ) : 0 ≤ latticeLaw ϖ δ n i := by
  induction n generalizing i with
  | zero => simp only [latticeLaw]; split_ifs <;> norm_num
  | succ n ih =>
    have := (upProb_pos (δ := δ) h0).le
    have := (downProb_pos (δ := δ) h0).le
    have := stayProb_nonneg (δ := δ) h0.le h1
    have := ih (i - 1); have := ih i; have := ih (i + 1)
    simp only [latticeLaw]; positivity

theorem latticeLaw_eq_zero (ϖ δ : ℝ) (n : ℕ) (i : ℤ) (hi : (n : ℤ) < |i|) :
    latticeLaw ϖ δ n i = 0 := by
  induction n generalizing i with
  | zero => simp only [latticeLaw]; rw [ite_eq_right]; rintro rfl; simp at hi
  | succ n ih =>
    push_cast at hi
    simp only [latticeLaw]
    rw [ih, ih, ih] <;> first | simp | grind

theorem latticeLaw_eq_zero_of_notMem {n : ℕ} {i : ℤ} (hi : i ∉ Icc (-(n : ℤ)) n) :
    latticeLaw ϖ δ n i = 0 :=
  latticeLaw_eq_zero ϖ δ n i (by rw [mem_Icc, ← abs_le] at hi; exact not_le.1 hi)

/-- The generating function of the law, as a sum over all integers. -/
theorem hasSum_latticeLaw (ϖ δ : ℝ) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasSum (fun i : ℤ => (latticeLaw ϖ δ n i : ℂ) * w ^ i)
      ((upProb ϖ δ * w + stayProb ϖ δ + downProb ϖ δ * w⁻¹) ^ n) := by
  induction n with
  | zero =>
    convert! hasSum_ite_eq (0 : ℤ) (1 : ℂ) using 2 with i
    by_cases h : i = 0 <;> simp [latticeLaw, h]
  | succ n ih =>
    have h1 := ((Equiv.subRight (1 : ℤ)).hasSum_iff.2 ih).mul_left ((upProb ϖ δ : ℂ) * w)
    have h2 := ih.mul_left (stayProb ϖ δ : ℂ)
    have h3 := ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 ih).mul_left ((downProb ϖ δ : ℂ) * w⁻¹)
    convert! (h1.add h2).add h3 using 1
    · ext i
      simp only [latticeLaw, Function.comp, Equiv.subRight_apply, Equiv.coe_addRight,
        zpow_sub_one₀ hw, zpow_add_one₀ hw]
      push_cast; field_simp
    · ring

/-- The generating function of the law, as a finite sum. -/
theorem sum_latticeLaw_mul_zpow (ϖ δ : ℝ) (n : ℕ) {w : ℂ} (hw : w ≠ 0) :
    ∑ i ∈ Icc (-(n : ℤ)) n, (latticeLaw ϖ δ n i : ℂ) * w ^ i =
      (upProb ϖ δ * w + stayProb ϖ δ + downProb ϖ δ * w⁻¹) ^ n :=
  (hasSum_sum_of_ne_finset_zero fun i hi => by
    rw [latticeLaw_eq_zero_of_notMem hi]; simp).unique (hasSum_latticeLaw ϖ δ n hw)

/-- The generating function at a real point. -/
theorem sum_latticeLaw_mul_zpow_real (ϖ δ : ℝ) (n : ℕ) {w : ℝ} (hw : w ≠ 0) :
    ∑ i ∈ Icc (-(n : ℤ)) n, latticeLaw ϖ δ n i * w ^ i =
      (upProb ϖ δ * w + stayProb ϖ δ + downProb ϖ δ * w⁻¹) ^ n := by
  exact_mod_cast sum_latticeLaw_mul_zpow ϖ δ n (w := (w : ℂ)) (by exact_mod_cast hw)

theorem sum_latticeLaw (h0 : 0 ≤ ϖ) (δ : ℝ) (n : ℕ) :
    ∑ i ∈ Icc (-(n : ℤ)) n, latticeLaw ϖ δ n i = 1 := by
  simpa [upProb_add_stayProb_add_downProb (δ := δ) h0] using
    sum_latticeLaw_mul_zpow_real ϖ δ n one_ne_zero

/-- The mean of the price after `n` steps is one. -/
theorem sum_latticeLaw_mul_exp (h0 : 0 ≤ ϖ) (δ : ℝ) (n : ℕ) :
    ∑ i ∈ Icc (-(n : ℤ)) n, latticeLaw ϖ δ n i * Real.exp (i * δ) = 1 := by
  have := sum_latticeLaw_mul_zpow_real ϖ δ n (Real.exp_pos δ).ne'
  rw [upProb_exp_add h0, one_pow] at this
  rw [← this]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (i : ℝ), Real.exp_mul, Real.rpow_intCast]

end AmericanCallFullSurfaceMinimaxFactor
