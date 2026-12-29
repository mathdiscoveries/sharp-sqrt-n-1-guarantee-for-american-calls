/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.WalkLaw

/-!
# The lattice walk with excursions

This file proves `exists_walk`. The proof follows the potential of the state: the payoff of the
call outside an excursion, and a linear function of the price in one. The potential dominates the
payoff, and in the mean it falls in step `n` by at most `walkError ... n`, because the start of an
excursion raises it. After the last step every excursion has ended, so the potential is the payoff.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory Finset

section
variable (δ : ℝ) (k : ℕ → ℝ) (ℓ : ℕ → ℤ)

/-- The potential. Outside an excursion it is the payoff of the call. In an excursion that started
at `x` it is linear in the price, zero at the lower end and equal to the payoff at the upper end
`exp ((x + 1) * δ)`. -/
def potential (n : ℕ) (τ : Option ℤ) (j : ℤ) : ℝ :=
  match τ with
  | none => max (Real.exp (j * δ) - k n) 0
  | some x => (Real.exp (j * δ) - Real.exp (ℓ n * δ)) * (Real.exp (((x + 1 : ℤ) : ℝ) * δ) - k n) /
      (Real.exp (((x + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ))

/-- What the potential gains when an excursion starts at `j` in step `n`. -/
def startGain (n : ℕ) (j : ℤ) : ℝ :=
  (Real.exp (((j + 1 : ℤ) : ℝ) * δ) - Real.exp (j * δ)) * (k (n + 1) - Real.exp (ℓ n * δ)) /
    (Real.exp (((j + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ))

open Classical in
/-- A bound for what the potential loses at `j` in the second half of step `n`, when the strike
goes from `k n` to `k (n + 1)` and excursions start and end. -/
def lossAt (ϖ : ℝ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (R : ℤ) (n : ℕ) (τ : Option ℤ) (j : ℤ) : ℝ :=
  match τ with
  | none => if k n < Real.exp (j * δ) then
      max (k (n + 1) - k n -
        if last n then 0 else startProb ϖ δ ℓ g last R n j * startGain δ k ℓ n j) 0 else 0
  | some _ => k (n + 1) - k n + if last n then k (n + 1) else 0

end

section
variable {ϖ δ : ℝ} {N : ℕ} {k : ℕ → ℝ} {ℓ : ℕ → ℤ} {g : ℕ → ℤ → ℝ} {last : ℕ → Prop} {R : ℤ}

theorem WalkInput.strike_nonneg (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) : 0 < k n :=
  (Real.exp_pos _).trans_le (h.low_le n)

theorem moveMean_add (δ a : ℝ) (G H : ℤ → ℝ) (i : ℤ) :
    moveMean δ a (fun j => G j + H j) i = moveMean δ a G i + moveMean δ a H i := by
  unfold moveMean; ring

/-- First half of a step: a move does not lower the mean of the potential. -/
theorem WalkInput.potential_move (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (τ : Option ℤ) (i : ℤ) :
    potential δ k ℓ n τ i ≤
      moveMean δ (moveRate ϖ δ ℓ g last R n (τ, i)) (potential δ k ℓ n τ) i := by
  have hm := excursion_mean δ i
  have hs := excursion_add δ
  have hu := excursionUp_nonneg δ
  have hd := excursionDown_nonneg δ
  cases τ with
  | none =>
    obtain ⟨h0, h1⟩ := h.moveRate_mem n (none, i)
    generalize moveRate ϖ δ ℓ g last R n (none, i) = a at h0 h1
    simp only [potential, moveMean]
    have b1 : ∀ j : ℤ, Real.exp (j * δ) - k n ≤ max (Real.exp (j * δ) - k n) 0 := fun j =>
      le_max_left _ _
    have b2 : ∀ j : ℤ, 0 ≤ max (Real.exp (j * δ) - k n) 0 := fun j => le_max_right _ _
    have c0 : 0 ≤ 1 - a := sub_nonneg.2 h1
    have c1 := mul_nonneg h0 hu
    have c2 := mul_nonneg h0 hd
    refine max_le ?_ ?_
    · have d0 := mul_le_mul_of_nonneg_left (b1 i) c0
      have d1 := mul_le_mul_of_nonneg_left (b1 (i + 1)) c1
      have d2 := mul_le_mul_of_nonneg_left (b1 (i - 1)) c2
      calc _ = (1 - a) * (Real.exp (i * δ) - k n) +
            a * excursionUp δ * (Real.exp (((i + 1 : ℤ) : ℝ) * δ) - k n) +
            a * excursionDown δ * (Real.exp (((i - 1 : ℤ) : ℝ) * δ) - k n) := by
              linear_combination (-a) * hm + a * k n * hs
        _ ≤ _ := by linarith
    · have := b2 i; have := b2 (i + 1); have := b2 (i - 1)
      positivity
  | some x =>
    refine le_of_eq ?_
    simp only [potential, moveMean, moveRate]
    have : ∀ a b c d : ℝ, (a - b) * c / d = a * (c / d) - b * (c / d) := fun a b c d => by ring
    simp only [this]
    generalize (Real.exp (((x + 1 : ℤ) : ℝ) * δ) - k n) /
      (Real.exp (((x + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ)) = q
    linear_combination (-q) * hm + Real.exp (ℓ n * δ) * q * hs

theorem WalkInput.startGain_nonneg (h : WalkInput ϖ δ N k ℓ g last R) {n : ℕ} {j : ℤ}
    (hj : g n j ≠ 0) : 0 ≤ startGain δ k ℓ n j := by
  have h1 := (h.weight_support n j hj).1
  have h2 := h.exp_lt (show ℓ n < j + 1 by lia)
  have h3 := h.exp_lt (show j < j + 1 by lia)
  have h4 := (h.low_le n).trans (h.strike_mono n.le_succ)
  exact div_nonneg (mul_nonneg (sub_nonneg.2 h3.le) (sub_nonneg.2 h4)) (sub_nonneg.2 h2.le)

/-- Second half of a step: the change of the strike, and the start and the end of excursions, lower
the potential by at most `lossAt` in the mean. -/
theorem WalkInput.potential_switch (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (τ : Option ℤ) (j : ℤ)
    (hτ : ∀ x, τ = some x → ℓ n ≤ j ∧ j ≤ x + 1 ∧ ℓ n < x ∧ g n x ≠ 0) :
    potential δ k ℓ n τ j ≤
      switchMean ϖ δ ℓ g last R n τ j (fun s => potential δ k ℓ (n + 1) s.1 s.2) +
        lossAt δ k ℓ ϖ g last R n τ j := by
  classical
  have hk := h.strike_mono n.le_succ
  have hk0 := h.strike_nonneg n
  have hy := h.low_le n
  have hy0 := Real.exp_pos (ℓ n * δ)
  cases τ with
  | none =>
    have hp := h.startProb_mem n j
    by_cases hc : ¬ last n ∧ g n j ≠ 0
    · obtain ⟨h1, -, h3⟩ := h.weight_support n j hc.2
      have h4 := h.exp_lt h1
      have h5 := h.exp_lt (show j < j + 1 by lia)
      have hH := h.startGain_nonneg hc.2
      have hpot : potential δ k ℓ (n + 1) (some j) j =
          Real.exp (j * δ) - k (n + 1) + startGain δ k ℓ n j := by
        have h6 : Real.exp (((j + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ) ≠ 0 := by linarith
        have h7 : ∀ X y z κ : ℝ, X - y ≠ 0 →
            (z - y) * (X - κ) / (X - y) = z - κ + (X - z) * (κ - y) / (X - y) := by
          intro X y z κ hX; field_simp; ring
        simp only [potential, startGain, (h.persist n hc.1).1]
        exact h7 _ _ _ _ h6
      have e1 : nextType ℓ g last n none j true = some j := by simp [nextType, hc.1, hc.2]
      have e2 : nextType ℓ g last n none j false = none := by simp [nextType]
      have e3 : potential δ k ℓ (n + 1) none j = Real.exp (j * δ) - k (n + 1) :=
        max_eq_left (by linarith)
      have hpH := mul_nonneg hp.1 hH
      simp only [switchMean, e1, e2, hpot, e3, lossAt, hc.1, ite_false]
      split_ifs with hz
      · have := le_max_left (k (n + 1) - k n - startProb ϖ δ ℓ g last R n j * startGain δ k ℓ n j) 0
        simp only [potential]
        rw [max_eq_left (by linarith)]
        linarith
      · simp only [potential]
        rw [max_eq_right (by linarith)]
        linarith
    · have e1 : ∀ b, nextType ℓ g last n none j b = none := by
        intro b; simp only [nextType]; exact ite_eq_right fun hh => hc hh.2
      have e2 : (if last n then 0 else startProb ϖ δ ℓ g last R n j * startGain δ k ℓ n j) = 0 := by
        split_ifs with hl
        · rfl
        · have hg : g n j = 0 := by by_contra hg; exact hc ⟨hl, hg⟩
          simp [startProb, inflow, hg]
      simp only [switchMean, e1, lossAt, e2, sub_zero, potential]
      have b1 := le_max_left (Real.exp (j * δ) - k (n + 1)) 0
      have b2 := le_max_right (Real.exp (j * δ) - k (n + 1)) 0
      split_ifs with hz
      · have := le_max_left (k (n + 1) - k n) 0
        rw [max_eq_left (by linarith : 0 ≤ Real.exp (j * δ) - k n)]
        linarith
      · rw [max_eq_right (by linarith : Real.exp (j * δ) - k n ≤ 0)]
        linarith
  | some x =>
    obtain ⟨h1, h2, h3, h4⟩ := hτ x rfl
    have a1 := h.exp_le h1
    have a2 := h.exp_le h2
    have a3 := h.exp_lt h3
    have a4 := h.exp_lt (show x < x + 1 by lia)
    have a5 := (h.weight_support n x h4).2.2
    set X := Real.exp (((x + 1 : ℤ) : ℝ) * δ) with hX
    set y := Real.exp (ℓ n * δ) with hyd
    set z := Real.exp (j * δ) with hz
    have hXy : 0 < X - y := by linarith
    have b1 := le_max_left (z - k (n + 1)) 0
    have b2 := le_max_right (z - k (n + 1)) 0
    simp only [switchMean, lossAt, nextType]
    by_cases hl : last n
    · simp only [hl, true_or, ite_true, potential, ← hX, ← hyd, ← hz]
      have : (z - y) * (X - k n) / (X - y) ≤ z - y := by
        rw [div_le_iff₀ hXy]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · by_cases hj1 : j ≤ ℓ n
      · have : j = ℓ n := le_antisymm hj1 h1
        have hzy : z = y := by rw [hz, this]
        simp only [hl, hj1, true_or, or_true, ite_true, ite_false, potential, ← hX, ← hyd, ← hz]
        rw [hzy, sub_self, zero_mul, zero_div, ← hzy]
        linarith
      · by_cases hj2 : x < j
        · have : j = x + 1 := by lia
          have hzX : z = X := by rw [hz, this]
          simp only [hl, hj2, or_true, ite_true, ite_false, potential, ← hX, ← hyd, ← hz]
          rw [hzX] at b1 ⊢
          rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hXy.ne']
          linarith
        · simp only [hl, hj1, hj2, or_false, ite_false, potential, (h.persist n hl).1, ← hX, ← hyd,
            ← hz]
          have c1 : (z - y) / (X - y) ≤ 1 := (div_le_one hXy).2 (by linarith)
          have c2 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 hk)
          have c3 : (z - y) * (X - k n) / (X - y) = (z - y) * (X - k (n + 1)) / (X - y) +
              (k (n + 1) - k n) * ((z - y) / (X - y)) := by ring
          rw [c3]; linarith

/-- One whole step, for a state that the chain can reach. -/
theorem WalkInput.potential_step (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (s : Option ℤ × ℤ)
    (hs : ∀ x, s.1 = some x → ℓ n < s.2 ∧ s.2 ≤ x ∧ g n x ≠ 0) :
    potential δ k ℓ n s.1 s.2 ≤
      moveMean δ (moveRate ϖ δ ℓ g last R n s) (fun j =>
        switchMean ϖ δ ℓ g last R n s.1 j fun s' => potential δ k ℓ (n + 1) s'.1 s'.2) s.2 +
      moveMean δ (moveRate ϖ δ ℓ g last R n s) (lossAt δ k ℓ ϖ g last R n s.1) s.2 := by
  refine (h.potential_move n s.1 s.2).trans ?_
  rw [← moveMean_add]
  obtain ⟨τ, i⟩ := s
  have hu := excursionUp_nonneg δ
  have hd := excursionDown_nonneg δ
  obtain ⟨h0, h1⟩ := h.moveRate_mem n (τ, i)
  cases τ with
  | none =>
    have e : ∀ j, _ := fun j => h.potential_switch n none j (by simp)
    unfold moveMean
    exact add_le_add (mul_le_mul_of_nonneg_left (e i) (sub_nonneg.2 h1))
      (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (e _) hu)
        (mul_le_mul_of_nonneg_left (e _) hd)) h0)
  | some x =>
    obtain ⟨c1, c2, c3⟩ := hs x rfl
    dsimp only at c1 c2
    have e : ∀ j, ℓ n ≤ j ∧ j ≤ x + 1 → _ := fun j hj => h.potential_switch n (some x) j
      (by rintro _ ⟨⟩; exact ⟨hj.1, hj.2, by lia, c3⟩)
    unfold moveMean
    simp only [moveRate, sub_self, zero_mul, zero_add, one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (e _ ⟨by lia, by lia⟩) hu)
      (mul_le_mul_of_nonneg_left (e _ ⟨by lia, by lia⟩) hd)

/-- The potential dominates the payoff, for a state that the chain can reach. -/
theorem WalkInput.payoff_le_potential (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (s : Option ℤ × ℤ)
    (hs : ∀ x, s.1 = some x → ℓ n < s.2 ∧ s.2 ≤ x ∧ g n x ≠ 0) :
    max (Real.exp (s.2 * δ) - k n) 0 ≤ potential δ k ℓ n s.1 s.2 := by
  obtain ⟨_ | x, i⟩ := s
  · exact le_rfl
  · obtain ⟨c1, c2, c3⟩ := hs x rfl
    dsimp only at c1 c2
    have a1 := h.exp_lt c1
    have a2 := h.exp_le c2
    have a3 := h.exp_lt (show x < x + 1 by lia)
    have a4 := (h.weight_support n x c3).2.2
    have a5 := h.strike_mono n.le_succ
    have a6 := h.low_le n
    simp only [potential]
    have hXy : 0 < Real.exp (((x + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ) := by linarith
    refine max_le ?_ (div_nonneg (mul_nonneg (by linarith) (by linarith)) hXy.le)
    rw [le_div_iff₀ hXy]
    nlinarith [mul_nonneg (sub_nonneg.2 (a2.trans a3.le)) (sub_nonneg.2 a6)]

theorem WalkInput.lossAt_nonneg (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (τ : Option ℤ) (j : ℤ) :
    0 ≤ lossAt δ k ℓ ϖ g last R n τ j := by
  have hk := h.strike_mono n.le_succ
  have hk0 := h.strike_nonneg (n + 1)
  cases τ with
  | none => simp only [lossAt]; split_ifs <;> first | exact le_max_right _ _ | exact le_rfl
  | some x => simp only [lossAt]; split_ifs <;> linarith

open Classical in
/-- The loss outside the excursions at `j`, weighted with the mass that arrives there, is at most
the term of `walkError` at `j`. -/
theorem WalkInput.arrival_mul_loss_le (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    lossAt δ k ℓ ϖ g last R n none j * slowArrival ϖ δ ℓ g last R n j ≤
      if k n < Real.exp (j * δ) then
        max (latticeLaw ϖ δ (n + 1) j * (k (n + 1) - k n) -
          if last n then 0 else g n j * (k (n + 1) - Real.exp (ℓ n * δ)) * Real.tanh (δ / 2)) 0
      else 0 := by
  have hk := sub_nonneg.2 (h.strike_mono n.le_succ)
  have ha := h.arrival_nonneg n j
  have hq := mul_le_mul_of_nonneg_right (h.arrival_le n j) hk
  have hgain : slowArrival ϖ δ ℓ g last R n j *
      (if last n then 0 else startProb ϖ δ ℓ g last R n j * startGain δ k ℓ n j) =
      if last n then 0 else g n j * (k (n + 1) - Real.exp (ℓ n * δ)) * Real.tanh (δ / 2) := by
    have h1 := h.startProb_mul n j
    split_ifs with hl
    · exact mul_zero _
    · rw [ite_eq_right hl] at h1
      rw [← mul_assoc, h1]
      by_cases hg : g n j = 0
      · simp [inflow, hg]
      · have h2 := h.exp_lt (show ℓ n < j + 1 by have := (h.weight_support n j hg).1; lia)
        have h3 : Real.exp (((j + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ) ≠ 0 := by linarith
        have h4 : Real.tanh (δ / 2) = (Real.exp δ - 1) / (1 + Real.exp δ) := by
          have e1 : Real.exp (δ / 2) = Real.exp (-(δ / 2)) * Real.exp δ := by
            rw [← Real.exp_add]; ring_nf
          have := Real.exp_pos (-(δ / 2))
          have := Real.exp_pos δ
          rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, e1]
          field_simp
          ring
        have h5 := Real.exp_pos δ
        have h6 := Real.exp_pos (j * δ)
        have h7 : ∀ w z e y κ : ℝ, 0 < z → 0 < e → z * e - y ≠ 0 →
            w * (z * e - y) / (z * (1 + e)) * ((z * e - z) * (κ - y) / (z * e - y)) =
              w * (κ - y) * ((e - 1) / (1 + e)) := by
          intro w z e y κ hz he hy
          field_simp
        unfold inflow startGain
        rw [lattice_succ] at h3 ⊢
        rw [h4]
        exact h7 _ _ _ _ _ h6 h5 h3
  simp only [lossAt]
  by_cases hz : k n < Real.exp (j * δ)
  · rw [ite_eq_left hz, ite_eq_left hz, mul_comm, mul_max_of_nonneg _ _ ha, mul_zero, mul_sub,
      hgain]
    exact max_le_max (sub_le_sub_right hq _) le_rfl
  · rw [ite_eq_right hz, ite_eq_right hz, zero_mul]

variable {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → Option ℤ × ℤ}
  {F : ℕ → MeasurableSpace Ω}

/-- The mean loss of the potential in step `n` is at most `walkError`. -/
theorem IsExcursionChain.integral_loss_le (hX : IsExcursionChain ϖ δ ℓ g last R P X F)
    [IsProbabilityMeasure P] (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) :
    ∫ ω, moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω)) (lossAt δ k ℓ ϖ g last R n (X n ω).1)
      (X n ω).2 ∂P ≤ walkError ϖ δ k ℓ g last n := by
  classical
  have hint : ∀ f : Option ℤ × ℤ → ℝ, Integrable (fun ω => f (X n ω)) P := fun f =>
    hX.integrable n _ (hX.measurable n ℝ _ f)
  have hL := hX.law h n
  set J := Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1) with hJ
  set β : ℝ := k (n + 1) - k n + if last n then k (n + 1) else 0 with hβ
  have hβ0 : 0 ≤ β := h.lossAt_nonneg n (some 0) 0
  let Φ : ℤ → Option ℤ → ℝ := fun j τ => match τ with
    | none => lossAt δ k ℓ ϖ g last R n none j
    | some _ => 0
  let ex : Option ℤ × ℤ → ℝ := fun s => match s.1 with
    | none => 0
    | some _ => 1
  have hpt : ∀ ω, moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (lossAt δ k ℓ ϖ g last R n (X n ω).1) (X n ω).2 =
      ∑ j ∈ J, moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
        (fun j' => if j' = j then Φ j (X n ω).1 else 0) (X n ω).2 + β * ex (X n ω) := by
    intro ω
    have hs := abs_le.1 (hX.state h n ω).1
    generalize X n ω = s at hs
    obtain ⟨_ | x, i⟩ := s
    · dsimp only at hs
      have e : ∀ i' ∈ J, ∑ j ∈ J, (if i' = j then Φ j none else 0) = Φ i' none := fun i' hi' => by
        rw [Finset.sum_ite_eq J i', ite_eq_left hi']
      simp only [moveMean, ex, mul_zero, add_zero]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, e i (Finset.mem_Icc.2 ⟨by lia, by lia⟩),
        e (i + 1) (Finset.mem_Icc.2 ⟨by lia, by lia⟩),
        e (i - 1) (Finset.mem_Icc.2 ⟨by lia, by lia⟩)]
    · have e1 := excursion_add δ
      simp only [moveMean, Φ, ite_self, mul_zero, add_zero, Finset.sum_const_zero, zero_add, ex,
        lossAt, ← hβ]
      linear_combination moveRate ϖ δ ℓ g last R n (some x, i) * β * e1
  have hex : ∫ ω, ex (X n ω) ∂P ≤ upProb ϖ δ + downProb ϖ δ := by
    set J' := Icc (-(n : ℤ)) (n : ℤ) with hJ'
    have e1 : ∀ (f : Option ℤ × ℤ → ℝ) ω, f (X n ω) =
        ∑ i ∈ J', if (X n ω).2 = i then f (X n ω) else 0 := by
      intro f ω
      have hs := abs_le.1 (hX.state h n ω).1
      rw [Finset.sum_ite_eq J', ite_eq_left (Finset.mem_Icc.2 ⟨by lia, by lia⟩)]
    have e2 : ∀ f : Option ℤ × ℤ → ℝ, ∫ ω, f (X n ω) ∂P =
        ∑ i ∈ J', ∫ ω, (if (X n ω).2 = i then f (X n ω) else 0) ∂P := by
      intro f
      rw [← integral_finsetSum _ fun i _ => hint fun s => if s.2 = i then f s else 0]
      exact integral_congr_ae (ae_of_all _ (e1 f))
    have e3 := e2 fun _ => 1
    simp only [hL.1, integral_const, probReal_univ, smul_eq_mul, mul_one] at e3
    rw [e2 ex]
    calc _ ≤ ∑ i ∈ J', (upProb ϖ δ + downProb ϖ δ) * latticeLaw ϖ δ n i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hX.integral_at h hL i ex]
          simp only [ex, mul_zero, zero_add, sub_zero, mul_one]
          exact h.sum_excursionMass_le n i
      _ = _ := by rw [← Finset.mul_sum, ← e3, mul_one]
  have i1 : ∀ j ∈ J, Integrable (fun ω => moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (fun j' => if j' = j then Φ j (X n ω).1 else 0) (X n ω).2) P := fun j _ =>
    hint fun s => moveMean δ (moveRate ϖ δ ℓ g last R n s)
      (fun j' => if j' = j then Φ j s.1 else 0) s.2
  simp_rw [hpt]
  rw [integral_add (integrable_finsetSum _ i1) ((hint ex).const_mul β), integral_finsetSum _ i1,
    integral_const_mul]
  have h1 : ∑ j ∈ J, ∫ ω, moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (fun j' => if j' = j then Φ j (X n ω).1 else 0) (X n ω).2 ∂P ≤
      ∑ i ∈ J, if k n < Real.exp (i * δ) then
        max (latticeLaw ϖ δ (n + 1) i * (k (n + 1) - k n) -
          if last n then 0 else g n i * (k (n + 1) - Real.exp (ℓ n * δ)) * Real.tanh (δ / 2)) 0
        else 0 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hX.integral_arrival h hL j (Φ j)]
    simp only [Φ, mul_zero, Finset.sum_const_zero, add_zero]
    exact h.arrival_mul_loss_le n j
  have h2 := mul_le_mul_of_nonneg_left hex hβ0
  unfold walkError
  rw [← hJ, add_assoc]
  refine add_le_add h1 (h2.trans (le_of_eq ?_))
  rw [hβ]
  split_ifs <;> ring

/-- The potential along the chain, up to the losses, is a submartingale: this is its form against a
nonnegative weight that is known at time `n`. -/
theorem IsExcursionChain.integral_potential_le (hX : IsExcursionChain ϖ δ ℓ g last R P X F)
    (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (A : Ω → ℝ) (hA : Measurable[F n] A)
    (hA0 : ∀ ω, 0 ≤ A ω) {N' : ℕ} (hn : n ≤ N') :
    ∫ ω, A ω * potential δ k ℓ n (X n ω).1 (X n ω).2 ∂P ≤
      ∫ ω, A ω * potential δ k ℓ N' (X N' ω).1 (X N' ω).2 ∂P +
        ∑ j ∈ Ico n N', ∫ ω, A ω * moveMean δ (moveRate ϖ δ ℓ g last R j (X j ω))
          (lossAt δ k ℓ ϖ g last R j (X j ω).1) (X j ω).2 ∂P := by
  induction N', hn using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hAj : Measurable[F j] A := hA.mono (hX.mono hj) le_rfl
    have hint : ∀ f : Option ℤ × ℤ → ℝ, Integrable (fun ω => A ω * f (X j ω)) P := fun f =>
      hX.integrable j _ (hAj.mul (hX.measurable j ℝ _ f))
    rw [Finset.sum_Ico_succ_top hj]
    refine ih.trans ?_
    have h1 : ∫ ω, A ω * potential δ k ℓ j (X j ω).1 (X j ω).2 ∂P ≤
        ∫ ω, A ω * potential δ k ℓ (j + 1) (X (j + 1) ω).1 (X (j + 1) ω).2 ∂P +
        ∫ ω, A ω * moveMean δ (moveRate ϖ δ ℓ g last R j (X j ω))
          (lossAt δ k ℓ ϖ g last R j (X j ω).1) (X j ω).2 ∂P := by
      rw [hX.markov j A (fun s => potential δ k ℓ (j + 1) s.1 s.2) hAj]
      have i1 := hint fun s => moveMean δ (moveRate ϖ δ ℓ g last R j s) (fun j' =>
        switchMean ϖ δ ℓ g last R j s.1 j' fun s' => potential δ k ℓ (j + 1) s'.1 s'.2) s.2
      have i2 := hint fun s => moveMean δ (moveRate ϖ δ ℓ g last R j s)
        (lossAt δ k ℓ ϖ g last R j s.1) s.2
      rw [← integral_add i1 i2]
      refine integral_mono (hint fun s => potential δ k ℓ j s.1 s.2) (i1.add i2) fun ω => ?_
      have := mul_le_mul_of_nonneg_left
        (h.potential_step j (X j ω) (hX.state h j ω).2) (hA0 ω)
      simp only
      rw [← mul_add]; exact this
    linarith

/-- **The lattice walk with excursions.** The position is a lattice walk with the law `latticeLaw`,
moves by at most one place in a step, and its price `exp (pos n * δ)` is a martingale. For a call
with strikes `k`, a randomised exercise at the steps `n₀, ..., N` is worth at most the call at the
step `N`, up to the sum of the numbers `walkError`. -/
theorem exists_walk {ϖ δ : ℝ} {N : ℕ} {k : ℕ → ℝ} {ℓ : ℕ → ℤ} {g : ℕ → ℤ → ℝ}
    {last : ℕ → Prop} {R : ℤ} (h : WalkInput ϖ δ N k ℓ g last R) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (pos : ℕ → Ω → ℤ) (_ : ∀ n, Measurable (pos n)),
      (∀ ω, pos 0 ω = 0) ∧ (∀ n ω, |pos (n + 1) ω - pos n ω| ≤ 1) ∧
      (∀ n i, P.real {ω | pos n ω = i} = latticeLaw ϖ δ n i) ∧
      (∀ n (ξ : Ω → ℝ), Measurable[⨆ j ≤ n, MeasurableSpace.comap (pos j) ⊤] ξ →
        (∀ ω, 0 ≤ ξ ω ∧ ξ ω ≤ 1) →
        ∫ ω, (Real.exp (pos (n + 1) ω * δ) - Real.exp (pos n ω * δ)) * ξ ω ∂P = 0) ∧
      ∀ (n₀ : ℕ) (ρ : ℕ → Ω → ℝ),
        (∀ n, Measurable[⨆ j ≤ n, MeasurableSpace.comap (pos j) ⊤] (ρ n)) → (∀ n ω, 0 ≤ ρ n ω) →
        (∀ ω, ∑ n ∈ Finset.Icc n₀ N, ρ n ω ≤ 1) →
        ∑ n ∈ Finset.Icc n₀ N, ∫ ω, max (Real.exp (pos n ω * δ) - k n) 0 * ρ n ω ∂P ≤
          ∫ ω, max (Real.exp (pos N ω * δ) - k N) 0 ∂P +
            ∑ n ∈ Finset.Ico n₀ N, walkError ϖ δ k ℓ g last n := by
  classical
  obtain ⟨Ω, m, P, hP, X, F, hX⟩ := h.exists_chain
  have hposF : ∀ n, Measurable[F n] fun ω => (X n ω).2 := fun n =>
    hX.measurable n ℤ _ fun s => s.2
  have hsup : ∀ n, (⨆ j ≤ n, MeasurableSpace.comap (fun ω => (X j ω).2) ⊤) ≤ F n := fun n =>
    iSup₂_le fun j hj => (hposF j).comap_le.trans (hX.mono hj)
  refine ⟨Ω, m, P, hP, fun n ω => (X n ω).2, fun n => (hposF n).mono (hX.le n) le_rfl,
    fun ω => by simp only [hX.init], fun n ω => ?_, fun n i => ?_, fun n ξ hξ _ => ?_,
    fun n₀ ρ hρ hρ0 hρ1 => ?_⟩
  · obtain ⟨j, b, h1, h2⟩ := hX.step n ω
    simp only [h2]; exact h1
  · have h1 : MeasurableSet {ω | (X n ω).2 = i} :=
      (hposF n).mono (hX.le n) le_rfl (measurableSet_singleton i)
    rw [← (hX.law h n).1 i, ← integral_indicator_one h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [Set.indicator_apply]
  · have hξ' : Measurable[F n] ξ := hξ.mono (hsup n) le_rfl
    have h1 := hX.markov n ξ (fun s => Real.exp (s.2 * δ)) hξ'
    have h2 : ∀ s : Option ℤ × ℤ, moveMean δ (moveRate ϖ δ ℓ g last R n s) (fun j =>
        switchMean ϖ δ ℓ g last R n s.1 j fun s => Real.exp (s.2 * δ)) s.2 =
          Real.exp (s.2 * δ) := by
      rintro ⟨τ, i⟩
      have e1 : ∀ j : ℤ, switchMean ϖ δ ℓ g last R n τ j (fun s => Real.exp (s.2 * δ)) =
          Real.exp (j * δ) := by
        intro j; cases τ <;> simp only [switchMean]
        ring
      simp only [e1, moveMean]
      linear_combination (moveRate ϖ δ ℓ g last R n (τ, i)) * excursion_mean δ i
    simp only [h2] at h1
    have i1 : Integrable (fun ω => ξ ω * Real.exp ((X (n + 1) ω).2 * δ)) P :=
      hX.integrable (n + 1) _ ((hξ'.mono (hX.mono n.le_succ) le_rfl).mul
        (hX.measurable (n + 1) ℝ _ fun s => Real.exp (s.2 * δ)))
    have i2 : Integrable (fun ω => ξ ω * Real.exp ((X n ω).2 * δ)) P :=
      hX.integrable n _ (hξ'.mul (hX.measurable n ℝ _ fun s => Real.exp (s.2 * δ)))
    rw [← sub_eq_zero, ← integral_sub i1 i2] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  · have hρF : ∀ n, Measurable[F n] (ρ n) := fun n => (hρ n).mono (hsup n) le_rfl
    let V : ℕ → Ω → ℝ := fun n ω => potential δ k ℓ n (X n ω).1 (X n ω).2
    let L : ℕ → Ω → ℝ := fun n ω => moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (lossAt δ k ℓ ϖ g last R n (X n ω).1) (X n ω).2
    have hVm : ∀ n, Measurable[F n] (V n) := fun n =>
      hX.measurable n ℝ _ fun s => potential δ k ℓ n s.1 s.2
    have hLm : ∀ n, Measurable[F n] (L n) := fun n =>
      hX.measurable n ℝ _ fun s => moveMean δ (moveRate ϖ δ ℓ g last R n s)
        (lossAt δ k ℓ ϖ g last R n s.1) s.2
    have hL0 : ∀ n ω, 0 ≤ L n ω := by
      intro n ω
      obtain ⟨h0, h1⟩ := h.moveRate_mem n (X n ω)
      have := sub_nonneg.2 h1
      have := excursionUp_nonneg δ
      have := excursionDown_nonneg δ
      have hl := h.lossAt_nonneg n (X n ω).1
      have := hl (X n ω).2; have := hl ((X n ω).2 + 1); have := hl ((X n ω).2 - 1)
      simp only [L, moveMean]
      positivity
    have hVN : ∀ ω, V N ω = max (Real.exp ((X N ω).2 * δ) - k N) 0 := by
      intro ω
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := h.steps_pos; lia⟩
      have hl : last n := h.last_end
      obtain ⟨j, b, -, h2⟩ := hX.step n ω
      have : nextType ℓ g last n (X n ω).1 j b = none := by
        cases (X n ω).1 <;> simp [nextType, hl]
      simp only [V, h2, this, potential]
    have hmul : ∀ n ≤ N, ∀ j ≤ N, ∀ f : Ω → ℝ, Measurable[F j] f →
        Integrable (fun ω => ρ n ω * f ω) P := fun n hn j hj f hf =>
      hX.integrable N _ (((hρF n).mono (hX.mono hn) le_rfl).mul (hf.mono (hX.mono hj) le_rfl))
    let W : Ω → ℝ := fun ω => V N ω + ∑ j ∈ Ico n₀ N, L j ω
    have hW0 : ∀ ω, 0 ≤ W ω := fun ω =>
      add_nonneg (hVN ω ▸ le_max_right _ _) (Finset.sum_nonneg fun j _ => hL0 j ω)
    have hWm : Measurable[F N] W := (hVm N).add (Finset.measurable_fun_sum _ fun j hj =>
      (hLm j).mono (hX.mono (Finset.mem_Ico.1 hj).2.le) le_rfl)
    have step1 : ∀ n ∈ Icc n₀ N, ∫ ω, max (Real.exp ((X n ω).2 * δ) - k n) 0 * ρ n ω ∂P ≤
        ∫ ω, ρ n ω * W ω ∂P := by
      intro n hn
      obtain ⟨hn0, hnN⟩ := Finset.mem_Icc.1 hn
      have a1 : ∫ ω, max (Real.exp ((X n ω).2 * δ) - k n) 0 * ρ n ω ∂P ≤ ∫ ω, ρ n ω * V n ω ∂P := by
        have i1 := hmul n hnN n hnN _
          (hX.measurable n ℝ _ fun s => max (Real.exp (s.2 * δ) - k n) 0)
        simp_rw [mul_comm _ (ρ n _)]
        exact integral_mono i1 (hmul n hnN n hnN _ (hVm n)) fun ω =>
          mul_le_mul_of_nonneg_left (h.payoff_le_potential n (X n ω) (hX.state h n ω).2) (hρ0 n ω)
      refine a1.trans ((hX.integral_potential_le h n (ρ n) (hρF n) (hρ0 n) hnN).trans ?_)
      have a2 : ∀ j ∈ Ico n N, Integrable (fun ω => ρ n ω * L j ω) P := fun j hj =>
        hmul n hnN j (Finset.mem_Ico.1 hj).2.le _ (hLm j)
      rw [← integral_finsetSum _ a2, ← integral_add (hmul n hnN N le_rfl _ (hVm N))
        (integrable_finsetSum _ a2)]
      refine integral_mono ((hmul n hnN N le_rfl _ (hVm N)).add (integrable_finsetSum _ a2))
        (hmul n hnN N le_rfl _ hWm) fun ω => ?_
      simp only [W, mul_add, Finset.mul_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico_left hn0) fun j _ _ => mul_nonneg (hρ0 n ω) (hL0 j ω))
    refine (Finset.sum_le_sum step1).trans ?_
    have a3 : ∀ n ∈ Icc n₀ N, Integrable (fun ω => ρ n ω * W ω) P := fun n hn =>
      hmul n (Finset.mem_Icc.1 hn).2 N le_rfl _ hWm
    have a4 : ∀ j ∈ Ico n₀ N, Integrable (L j) P := fun j _ => hX.integrable j _ (hLm j)
    rw [← integral_finsetSum _ a3]
    calc _ ≤ ∫ ω, W ω ∂P := by
          refine integral_mono (integrable_finsetSum _ a3) (hX.integrable N _ hWm) fun ω => ?_
          simp only
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (hW0 ω) (hρ1 ω)
      _ = ∫ ω, V N ω ∂P + ∑ j ∈ Ico n₀ N, ∫ ω, L j ω ∂P := by
          rw [← integral_finsetSum _ a4]
          exact integral_add (hX.integrable N _ (hVm N)) (integrable_finsetSum _ a4)
      _ ≤ _ := by
          simp_rw [hVN]
          exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => hX.integral_loss_le h j)

end

end AmericanCallFullSurfaceMinimaxFactor
