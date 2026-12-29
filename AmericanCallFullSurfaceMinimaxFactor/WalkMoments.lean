/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.LatticeLaw
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fourth moments of the lattice walk

Take a process of integer positions that starts at `0`, moves by at most one place in each step on
every path, and has the marginal laws and the martingale property of the lattice walk
(`IsLatticeWalk`). With `0 < δ ≤ 1` and, in the first bound, `0 < ϖ ≤ 1`, this file bounds two
fourth moments. The one of the price after `n` steps is at most the exponential of a constant times
the variance time `n * (ϖ * δ ^ 2)`. The one of the increment over `j` steps is at most
`256 * δ ^ 4 * S * j ^ 2`, where `S` bounds the fourth moments of the price at the start of each of
these steps. In variance time `v = j * (ϖ * δ ^ 2)` with `ϖ > 0` this is `256 * S / ϖ ^ 2 * v ^ 2`,
uniformly in the mesh `0 < δ ≤ 1`.
-/

@[expose] public section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory Filter

/-- The events that depend only on the first `n` steps. -/
@[reducible] def stepAlg {Ω : Type} (pos : ℕ → Ω → ℤ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ j ≤ n, MeasurableSpace.comap (pos j) ⊤

/-- The properties of the walk that the moment bounds use. -/
structure IsLatticeWalk (ϖ δ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (pos : ℕ → Ω → ℤ) : Prop where
  measurable : ∀ n, Measurable (pos n)
  zero : ∀ ω, pos 0 ω = 0
  step : ∀ n ω, |pos (n + 1) ω - pos n ω| ≤ 1
  law : ∀ n i, P.real {ω | pos n ω = i} = latticeLaw ϖ δ n i
  mart : ∀ n (ξ : Ω → ℝ), Measurable[stepAlg pos n] ξ → (∀ ω, 0 ≤ ξ ω ∧ ξ ω ≤ 1) →
    ∫ ω, (Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) * ξ ω ∂P = 0

variable {ϖ δ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {pos : ℕ → Ω → ℤ}

namespace IsLatticeWalk

omit [IsProbabilityMeasure P] in
theorem mem_Icc (h : IsLatticeWalk ϖ δ P pos) (n : ℕ) (ω : Ω) :
    pos n ω ∈ Finset.Icc (-(n : ℤ)) n := by
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have h1 := abs_le.1 (h.step n ω)
    rw [Finset.mem_Icc] at ih ⊢
    push_cast; constructor <;> linarith [h1.1, h1.2, ih.1, ih.2]

/-- Every function of three positions is integrable, because the positions have finite range. -/
theorem integrable (h : IsLatticeWalk ϖ δ P pos) (Ψ : ℤ → ℤ → ℤ → ℝ) (a b c : ℕ) :
    Integrable (fun ω => Ψ (pos a ω) (pos b ω) (pos c ω)) P := by
  have hm : Measurable fun ω => Ψ (pos a ω) (pos b ω) (pos c ω) :=
    (measurable_of_countable fun p : ℤ × ℤ × ℤ => Ψ p.1 p.2.1 p.2.2).comp
      ((h.measurable a).prodMk ((h.measurable b).prodMk (h.measurable c)))
  refine Integrable.of_bound hm.aestronglyMeasurable
    (∑ p ∈ Finset.Icc (-(a : ℤ)) a ×ˢ Finset.Icc (-(b : ℤ)) b ×ˢ Finset.Icc (-(c : ℤ)) c,
      ‖Ψ p.1 p.2.1 p.2.2‖) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun p : ℤ × ℤ × ℤ => ‖Ψ p.1 p.2.1 p.2.2‖)
    (fun p _ => norm_nonneg _) (a := (pos a ω, pos b ω, pos c ω))
    (Finset.mem_product.2 ⟨h.mem_Icc a ω, Finset.mem_product.2 ⟨h.mem_Icc b ω, h.mem_Icc c ω⟩⟩)

/-- Means of functions of the position are finite sums against the lattice law. -/
theorem integral_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsLatticeWalk ϖ δ P pos) (n : ℕ) (f : ℤ → E) :
    ∫ ω, f (pos n ω) ∂P = ∑ i ∈ Finset.Icc (-(n : ℤ)) n, latticeLaw ϖ δ n i • f i := by
  have hs : ∀ i, MeasurableSet {ω | pos n ω = i} := fun i =>
    h.measurable n (measurableSet_singleton i)
  have h1 : ∀ ω, f (pos n ω) = ∑ i ∈ Finset.Icc (-(n : ℤ)) n,
      Set.indicator {ω | pos n ω = i} (fun _ => f i) ω := fun ω => by
    rw [Finset.sum_eq_single (pos n ω)]
    · simp
    · intro i _ hi; exact Set.indicator_of_notMem (fun h => hi h.symm) _
    · intro hn; exact absurd (h.mem_Icc n ω) hn
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => (integrable_const (f i)).indicator (hs i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (hs i), setIntegral_const, h.law]

omit [MeasurableSpace Ω] in
theorem measurable_stepAlg (pos : ℕ → Ω → ℤ) {j n : ℕ} (hj : j ≤ n) :
    Measurable[stepAlg pos n] (pos j) :=
  (comap_measurable (pos j)).mono (le_iSup₂ (f := fun j (_ : j ≤ n) =>
    MeasurableSpace.comap (pos j) ⊤) j hj) le_rfl

/-- The martingale property against a function of two earlier positions, which may be negative or
larger than one. The bound for the increments uses the cube of an earlier increment. -/
theorem integral_step_mul (h : IsLatticeWalk ϖ δ P pos) {m n : ℕ} (hmn : m ≤ n) (Ψ : ℤ → ℤ → ℝ) :
    ∫ ω, (Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) *
      Ψ (pos m ω) (pos n ω) ∂P = 0 := by
  set B : ℝ := (∑ p ∈ Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(n : ℤ)) n, |Ψ p.1 p.2|) + 1
  have hB0 : 0 < B := by positivity
  have hB : ∀ ω, |Ψ (pos m ω) (pos n ω)| ≤ B := fun ω =>
    (Finset.single_le_sum (f := fun p : ℤ × ℤ => |Ψ p.1 p.2|) (fun p _ => abs_nonneg _)
      (a := (pos m ω, pos n ω)) (Finset.mem_product.2 ⟨h.mem_Icc m ω, h.mem_Icc n ω⟩)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hm : Measurable[stepAlg pos n] fun ω => (Ψ (pos m ω) (pos n ω) + B) / (2 * B) :=
    (measurable_of_countable fun p : ℤ × ℤ => (Ψ p.1 p.2 + B) / (2 * B)).comp
      ((measurable_stepAlg pos hmn).prodMk (measurable_stepAlg pos le_rfl))
  have h1 := h.mart n _ hm fun ω => by
    have := abs_le.1 (hB ω)
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have h2 := h.mart n (fun _ => 1) measurable_const fun ω => by norm_num
  have e : ∀ ω, (Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) * Ψ (pos m ω) (pos n ω) =
      2 * B * ((Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) *
        ((Ψ (pos m ω) (pos n ω) + B) / (2 * B))) -
      B * ((Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) * 1) := fun ω => by
    field_simp; ring
  simp_rw [e]
  rw [integral_sub, integral_const_mul, integral_const_mul, h1, h2]
  · ring
  · exact (h.integrable (fun a b c => (Real.exp (c * δ) - Real.exp (b * δ)) *
      ((Ψ a b + B) / (2 * B))) m n (n + 1)).const_mul _
  · exact (h.integrable (fun _ b c => (Real.exp (c * δ) - Real.exp (b * δ)) * 1)
      m n (n + 1)).const_mul _

/-- The fourth moment grows at most exponentially in variance time, uniformly in the mesh. -/
theorem integral_pow_four_le (h : IsLatticeWalk ϖ δ P pos) (h0 : 0 < ϖ) (h1 : ϖ ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (n : ℕ) :
    ∫ ω, Real.exp (pos n ω * δ) ^ 4 ∂P ≤ Real.exp (7 * Real.exp 7 * (n * (ϖ * δ ^ 2))) := by
  have e1 := h.integral_eq n fun i : ℤ => Real.exp (i * δ) ^ 4
  rw [e1]
  have e2 : ∀ i : ℤ, latticeLaw ϖ δ n i • Real.exp (i * δ) ^ 4 =
      latticeLaw ϖ δ n i * Real.exp (4 * δ) ^ i := fun i => by
    rw [smul_eq_mul, ← Real.exp_nat_mul, ← Real.rpow_intCast, ← Real.exp_mul]
    congr 2; push_cast; ring
  simp_rw [e2]
  rw [sum_latticeLaw_mul_zpow_real ϖ δ n (Real.exp_pos _).ne', ← Real.exp_neg]
  have e3 : 7 * Real.exp 7 * (n * (ϖ * δ ^ 2)) = n * (7 * Real.exp 7 * (ϖ * δ ^ 2)) := by ring
  rw [e3, Real.exp_nat_mul]
  have hN := (stepNorm_pos (δ := δ) h0.le).le
  have hN1 : stepNorm ϖ δ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    nlinarith [Real.one_le_cosh (δ / 2)]
  have e4 : upProb ϖ δ * Real.exp (4 * δ) + stayProb ϖ δ + downProb ϖ δ * Real.exp (-(4 * δ)) =
      stepNorm ϖ δ * (1 - ϖ + ϖ * Real.cosh (7 * δ / 2)) := by
    have a1 : Real.exp (-(δ / 2)) * Real.exp (4 * δ) = Real.exp (7 * δ / 2) := by
      rw [← Real.exp_add]; ring_nf
    have a2 : Real.exp (δ / 2) * Real.exp (-(4 * δ)) = Real.exp (-(7 * δ / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [upProb, stayProb, downProb, Real.cosh_eq, ← a1, ← a2]; ring
  have hx : 49 * δ ^ 2 / 8 ≤ 7 := by nlinarith
  have hc : Real.cosh (7 * δ / 2) ≤ 1 + 7 * Real.exp 7 * δ ^ 2 := by
    have b1 := Real.cosh_le_exp_half_sq (7 * δ / 2)
    rw [show (7 * δ / 2) ^ 2 / 2 = 49 * δ ^ 2 / 8 by ring] at b1
    have b2 := Real.add_one_le_exp (-(49 * δ ^ 2 / 8))
    have b3 : Real.exp (49 * δ ^ 2 / 8) * Real.exp (-(49 * δ ^ 2 / 8)) = 1 := by
      rw [← Real.exp_add]; simp
    have b4 := Real.exp_le_exp.2 hx
    have b5 := Real.exp_pos (49 * δ ^ 2 / 8)
    have b6 : Real.exp (49 * δ ^ 2 / 8) ≤ 1 + 49 * δ ^ 2 / 8 * Real.exp (49 * δ ^ 2 / 8) := by
      nlinarith
    have b7 : 49 * δ ^ 2 / 8 * Real.exp (49 * δ ^ 2 / 8) ≤ 7 * δ ^ 2 * Real.exp 7 :=
      mul_le_mul (by nlinarith [sq_nonneg δ]) b4 b5.le (by positivity)
    linarith
  rw [e4]
  have hc0 := Real.cosh_pos (7 * δ / 2)
  refine pow_le_pow_left₀ (mul_nonneg hN (by nlinarith)) ?_ n
  calc stepNorm ϖ δ * (1 - ϖ + ϖ * Real.cosh (7 * δ / 2))
      ≤ 1 - ϖ + ϖ * Real.cosh (7 * δ / 2) := mul_le_of_le_one_left (by nlinarith) hN1
    _ ≤ 7 * Real.exp 7 * (ϖ * δ ^ 2) + 1 := by nlinarith
    _ ≤ _ := Real.add_one_le_exp _

omit [IsProbabilityMeasure P] in
/-- One step moves the price by at most `2 * δ` times the price. -/
theorem step_sq_le (h : IsLatticeWalk ϖ δ P pos) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) (ω : Ω) :
    (Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) ^ 2 ≤
      4 * δ ^ 2 * Real.exp (pos n ω * δ) ^ 2 := by
  have h1 : |((pos (n + 1) ω - pos n ω : ℤ) : ℝ) * δ| ≤ δ := by
    rw [abs_mul, abs_of_pos hδ]
    have : |((pos (n + 1) ω - pos n ω : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast h.step n ω
    nlinarith
  set u := ((pos (n + 1) ω - pos n ω : ℤ) : ℝ) * δ with hu
  have h2 : Real.exp (pos (n + 1) ω * δ) = Real.exp (pos n ω * δ) * Real.exp u := by
    rw [← Real.exp_add, hu]; congr 1; push_cast; ring
  have h3 : |Real.exp u - 1| ≤ 2 * δ :=
    (Real.abs_exp_sub_one_le (h1.trans hδ1)).trans (by linarith)
  have h4 : (Real.exp u - 1) ^ 2 ≤ (2 * δ) ^ 2 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg (Real.exp (pos n ω * δ)))]

/-- The fourth moment of the increment over `j` steps is at most a multiple of `j ^ 2`. In the limit
this gives the bound that Kolmogorov's criterion for continuous paths needs. -/
theorem integral_increment_pow_four_le (h : IsLatticeWalk ϖ δ P pos) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {S : ℝ} (m j : ℕ) (hS : ∀ i < j, ∫ ω, Real.exp (pos (m + i) ω * δ) ^ 4 ∂P ≤ S) :
    ∫ ω, (Real.exp (pos (m + j) ω * δ) - Real.exp (pos m ω * δ)) ^ 4 ∂P ≤
      256 * δ ^ 4 * S * j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih fun i hi => hS i (by omega)
    have hSj := hS j (by omega)
    have hS0 : 0 ≤ S := (integral_nonneg fun ω => by positivity).trans hSj
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : ∀ ω, (Real.exp (pos (m + (0 + 1)) ω * δ) - Real.exp (pos m ω * δ)) ^ 4 ≤
          16 * δ ^ 4 * Real.exp (pos (m + 0) ω * δ) ^ 4 := fun ω => by
        have := pow_le_pow_left₀ (sq_nonneg _) (h.step_sq_le hδ hδ1 m ω) 2
        simp only [zero_add, add_zero]
        nlinarith
      have h2 := integral_mono (h.integrable (fun a b _ =>
        (Real.exp (b * δ) - Real.exp (a * δ)) ^ 4) m (m + (0 + 1)) 0)
        ((h.integrable (fun a _ _ => Real.exp (a * δ) ^ 4) (m + 0) 0 0).const_mul (16 * δ ^ 4)) this
      rw [integral_const_mul] at h2
      refine h2.trans ?_
      have := mul_le_mul_of_nonneg_left hSj (by positivity : 0 ≤ 16 * δ ^ 4)
      have h3 : 0 ≤ δ ^ 4 * S := by positivity
      push_cast; nlinarith
    · have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj
      have hpt : ∀ ω, (Real.exp (pos (m + (j + 1)) ω * δ) - Real.exp (pos m ω * δ)) ^ 4 ≤
          (1 + 1 / j) * (Real.exp (pos (m + j) ω * δ) - Real.exp (pos m ω * δ)) ^ 4 +
          4 * ((Real.exp (pos (m + j + 1) ω * δ) - Real.exp (pos (m + j) ω * δ)) *
            (Real.exp (pos (m + j) ω * δ) - Real.exp (pos m ω * δ)) ^ 3) +
          (16 * j + 3) * (16 * δ ^ 4) * Real.exp (pos (m + j) ω * δ) ^ 4 := fun ω => by
        have hd := h.step_sq_le hδ hδ1 (m + j) ω
        rw [← add_assoc]
        set z := Real.exp (pos (m + j) ω * δ)
        set D := z - Real.exp (pos m ω * δ) with hD
        set d := Real.exp (pos (m + j + 1) ω * δ) - z with hd'
        have e : Real.exp (pos (m + j + 1) ω * δ) - Real.exp (pos m ω * δ) = D + d := by
          rw [hD, hd']; ring
        rw [e]
        have f1 : d ^ 4 ≤ 16 * δ ^ 4 * z ^ 4 := by
          have := pow_le_pow_left₀ (sq_nonneg _) hd 2
          nlinarith
        have f2 : (D + d) ^ 4 ≤ D ^ 4 + 4 * (d * D ^ 3) + 8 * (D ^ 2 * d ^ 2) + 3 * d ^ 4 := by
          nlinarith [mul_nonneg (sq_nonneg d) (sq_nonneg (D - d))]
        have f3 : D ^ 2 * d ^ 2 ≤ D ^ 2 * (4 * δ ^ 2 * z ^ 2) :=
          mul_le_mul_of_nonneg_left hd (sq_nonneg _)
        have f4 : 8 * (D ^ 2 * (4 * δ ^ 2 * z ^ 2)) ≤
            1 / j * D ^ 4 + 16 * j * (16 * δ ^ 4) * z ^ 4 := by
          have : 1 / j * D ^ 4 + 16 * j * (16 * δ ^ 4) * z ^ 4 - 8 * (D ^ 2 * (4 * δ ^ 2 * z ^ 2)) =
              1 / j * (D ^ 2 - 16 * j * δ ^ 2 * z ^ 2) ^ 2 := by field_simp; ring
          have h5 : 0 ≤ 1 / (j : ℝ) * (D ^ 2 - 16 * j * δ ^ 2 * z ^ 2) ^ 2 := by positivity
          linarith
        nlinarith
      have i1 := (h.integrable (fun a b _ => (Real.exp (b * δ) - Real.exp (a * δ)) ^ 4)
        m (m + j) 0).const_mul (1 + 1 / (j : ℝ))
      have i2 := (h.integrable (fun a b c => (Real.exp (c * δ) - Real.exp (b * δ)) *
        (Real.exp (b * δ) - Real.exp (a * δ)) ^ 3) m (m + j) (m + j + 1)).const_mul 4
      have i3 := (h.integrable (fun a _ _ => Real.exp (a * δ) ^ 4)
        (m + j) 0 0).const_mul ((16 * j + 3) * (16 * δ ^ 4))
      have i12 : Integrable (fun ω =>
          (1 + 1 / (j : ℝ)) * (Real.exp (pos (m + j) ω * δ) - Real.exp (pos m ω * δ)) ^ 4 +
          4 * ((Real.exp (pos (m + j + 1) ω * δ) - Real.exp (pos (m + j) ω * δ)) *
            (Real.exp (pos (m + j) ω * δ) - Real.exp (pos m ω * δ)) ^ 3)) P := i1.add i2
      refine (integral_mono (h.integrable (fun a b _ =>
        (Real.exp (b * δ) - Real.exp (a * δ)) ^ 4) m (m + (j + 1)) 0) (i12.add i3) hpt).trans ?_
      refine (integral_add i12 i3).le.trans ?_
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
        h.integral_step_mul (Nat.le_add_right m j)
          (fun a b => (Real.exp (b * δ) - Real.exp (a * δ)) ^ 3)]
      have g1 := mul_le_mul_of_nonneg_left ih' (by positivity : (0 : ℝ) ≤ 1 + 1 / j)
      have g2 := mul_le_mul_of_nonneg_left hSj
        (by positivity : (0 : ℝ) ≤ (16 * j + 3) * (16 * δ ^ 4))
      have g3 : (1 + 1 / (j : ℝ)) * (256 * δ ^ 4 * S * j ^ 2) =
          256 * δ ^ 4 * S * (j ^ 2 + j) := by field_simp
      have g4 : 0 ≤ δ ^ 4 * S := by positivity
      push_cast
      nlinarith

end IsLatticeWalk

end AmericanCallFullSurfaceMinimaxFactor
