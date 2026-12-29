/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Construction

/-!
# The masses of the excursions of the lattice walk

The lattice walk with excursions is built in `Walk.lean`. This file defines the masses that it must
carry, by a recursion in the number of steps, and proves what the construction needs from a
`WalkInput`: the excursion masses are nonnegative, they stay below a stationary profile, and the
excursions at one place never carry more mass than the walk moves from there in one step. It
follows that the step probabilities of the chain, `slowProb` and `startProb`, lie in `[0, 1]`.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open Finset

/-- The probability that an excursion steps up. -/
def excursionUp (δ : ℝ) : ℝ := 1 / (1 + Real.exp δ)

/-- The probability that an excursion steps down. -/
def excursionDown (δ : ℝ) : ℝ := Real.exp δ / (1 + Real.exp δ)

/-- The mass of the excursions that start at `x` at the end of step `n`, if `last n` is false. If
`last n` holds, no excursion starts and this number does not enter `excursionMass`. -/
def inflow (δ : ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (n : ℕ) (x : ℤ) : ℝ :=
  g n x * (Real.exp (((x + 1 : ℤ) : ℝ) * δ) - Real.exp (ℓ n * δ)) /
    (Real.exp (x * δ) * (1 + Real.exp δ))

open Classical in
/-- The mass, after `n` steps, of the excursions that started at `x` and are now at `i`. -/
def excursionMass (δ : ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) : ℕ → ℤ → ℤ → ℝ
  | 0, _, _ => 0
  | n + 1, x, i => if last n ∨ i ≤ ℓ n ∨ x < i then 0 else
      excursionUp δ * excursionMass δ ℓ g last n x (i - 1) +
        excursionDown δ * excursionMass δ ℓ g last n x (i + 1) +
        if i = x then inflow δ ℓ g n x else 0

/-! ## The excursion steps and the lattice -/

theorem excursionUp_nonneg (δ : ℝ) : 0 ≤ excursionUp δ := by unfold excursionUp; positivity

theorem excursionDown_nonneg (δ : ℝ) : 0 ≤ excursionDown δ := by unfold excursionDown; positivity

theorem excursion_add (δ : ℝ) : excursionUp δ + excursionDown δ = 1 := by
  unfold excursionUp excursionDown
  have := Real.exp_pos δ
  field_simp

theorem lattice_succ (δ : ℝ) (i : ℤ) :
    Real.exp (((i + 1 : ℤ) : ℝ) * δ) = Real.exp (i * δ) * Real.exp δ := by
  rw [← Real.exp_add]; push_cast; ring_nf

theorem lattice_pred (δ : ℝ) (i : ℤ) :
    Real.exp (((i - 1 : ℤ) : ℝ) * δ) = Real.exp (i * δ) / Real.exp δ := by
  rw [← Real.exp_sub]; push_cast; ring_nf

/-- Excursions are fair in the price. -/
theorem excursion_mean (δ : ℝ) (i : ℤ) :
    excursionUp δ * Real.exp (((i + 1 : ℤ) : ℝ) * δ) +
      excursionDown δ * Real.exp (((i - 1 : ℤ) : ℝ) * δ) = Real.exp (i * δ) := by
  rw [lattice_succ, lattice_pred]
  unfold excursionUp excursionDown
  have := Real.exp_pos δ
  field_simp
  ring

/-- The profile that dominates the excursion masses is stationary for the steps of an excursion. -/
theorem excursion_profile (δ y : ℝ) (i : ℤ) :
    excursionUp δ * (1 - y / Real.exp (((i - 1 : ℤ) : ℝ) * δ)) +
      excursionDown δ * (1 - y / Real.exp (((i + 1 : ℤ) : ℝ) * δ)) =
        1 - y / Real.exp (i * δ) := by
  rw [lattice_succ, lattice_pred]
  unfold excursionUp excursionDown
  have := Real.exp_pos δ
  have := Real.exp_pos (i * δ)
  field_simp
  ring

section
variable {ϖ δ : ℝ} {N : ℕ} {k : ℕ → ℝ} {ℓ : ℕ → ℤ} {g : ℕ → ℤ → ℝ} {last : ℕ → Prop} {R : ℤ}

theorem WalkInput.exp_le (h : WalkInput ϖ δ N k ℓ g last R) {i j : ℤ} (hij : i ≤ j) :
    Real.exp (i * δ) ≤ Real.exp (j * δ) := by
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right this h.mesh_pos.le)

theorem WalkInput.exp_lt (h : WalkInput ϖ δ N k ℓ g last R) {i j : ℤ} (hij : i < j) :
    Real.exp (i * δ) < Real.exp (j * δ) := by
  have : (i : ℝ) < j := by exact_mod_cast hij
  exact Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right this h.mesh_pos)

theorem WalkInput.stepNorm_eq (h : WalkInput ϖ δ N k ℓ g last R) :
    0 < stepNorm ϖ δ ∧ stepNorm ϖ δ * (1 - ϖ + ϖ * Real.cosh (δ / 2)) = 1 := by
  have h1 : 0 < 1 - ϖ + ϖ * Real.cosh (δ / 2) := by
    have := mul_le_mul_of_nonneg_left (Real.one_le_cosh (δ / 2)) h.laziness_pos.le
    linarith
  exact ⟨inv_pos.2 h1, inv_mul_cancel₀ h1.ne'⟩

/-- The three step probabilities, written with the probabilities of an excursion step. -/
theorem WalkInput.step_eq (h : WalkInput ϖ δ N k ℓ g last R) :
    0 ≤ upProb ϖ δ + downProb ϖ δ ∧
    upProb ϖ δ = (upProb ϖ δ + downProb ϖ δ) * excursionUp δ ∧
    downProb ϖ δ = (upProb ϖ δ + downProb ϖ δ) * excursionDown δ ∧
    stayProb ϖ δ = 1 - (upProb ϖ δ + downProb ϖ δ) := by
  obtain ⟨h1, h2⟩ := h.stepNorm_eq
  have h3 := h.laziness_pos
  have e1 : Real.exp (δ / 2) = Real.exp (-(δ / 2)) * Real.exp δ := by
    rw [← Real.exp_add]; ring_nf
  have := Real.exp_pos δ
  refine ⟨by unfold upProb downProb; positivity, ?_, ?_, ?_⟩
  · unfold upProb downProb excursionUp; rw [e1]; field_simp
  · unfold upProb downProb excursionDown; rw [e1]; field_simp
  · rw [Real.cosh_eq] at h2
    unfold upProb downProb stayProb; linarith

theorem WalkInput.latticeLaw_nonneg (h : WalkInput ϖ δ N k ℓ g last R) :
    ∀ n i, 0 ≤ latticeLaw ϖ δ n i := by
  obtain ⟨h1, h2, h3, h4⟩ := h.step_eq
  have hu : 0 ≤ upProb ϖ δ := h2 ▸ mul_nonneg h1 (excursionUp_nonneg δ)
  have hd : 0 ≤ downProb ϖ δ := h3 ▸ mul_nonneg h1 (excursionDown_nonneg δ)
  have hs : 0 ≤ stayProb ϖ δ := by linarith [h.move_le]
  intro n
  induction n with
  | zero => intro i; rw [latticeLaw]; split_ifs <;> norm_num
  | succ n ih =>
    intro i; rw [latticeLaw]
    have := ih (i - 1); have := ih i; have := ih (i + 1)
    positivity

theorem WalkInput.inflow_nonneg (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (x : ℤ) :
    0 ≤ inflow δ ℓ g n x := by
  unfold inflow
  by_cases hg : g n x = 0
  · simp [hg]
  · have h1 := h.exp_lt (show ℓ n < x + 1 by have := (h.weight_support n x hg).1; lia)
    have h2 := h.weight_nonneg n x
    have := sub_pos.2 h1
    positivity

theorem excursionMass_eq_zero (n : ℕ) (x i : ℤ) (hx : i ≤ ℓ n ∨ x < i)
    (hp : ∀ n, ¬ last n → ℓ (n + 1) = ℓ n ∧ g (n + 1) = g n) :
    excursionMass δ ℓ g last n x i = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [excursionMass]
    by_cases hl : last n
    · simp [hl]
    · rw [(hp n hl).1] at hx
      rw [ite_eq_left (Or.inr hx)]

/-- The excursion masses are nonnegative and stay below a stationary profile. The induction needs
the range `ℓ n ≤ i`, because an excursion can step to its lower end. -/
theorem WalkInput.excursionMass_bounds (h : WalkInput ϖ δ N k ℓ g last R) :
    ∀ n x i, 0 ≤ excursionMass δ ℓ g last n x i ∧ (ℓ n ≤ i → i ≤ x →
      excursionMass δ ℓ g last n x i ≤ g n x * (1 - Real.exp (ℓ n * δ) / Real.exp (i * δ))) := by
  have hu := excursionUp_nonneg δ
  have hd := excursionDown_nonneg δ
  have hprof : ∀ n x i, ℓ n ≤ i → 0 ≤ g n x * (1 - Real.exp (ℓ n * δ) / Real.exp (i * δ)) := by
    intro n x i hi
    refine mul_nonneg (h.weight_nonneg n x) (sub_nonneg.2 ?_)
    exact (div_le_one (Real.exp_pos _)).2 (h.exp_le hi)
  intro n
  induction n with
  | zero => intro x i; exact ⟨le_rfl, fun hi _ => hprof 0 x i hi⟩
  | succ n ih =>
    intro x i
    constructor
    · rw [excursionMass]
      split_ifs
      · exact le_rfl
      · have := (ih x (i - 1)).1; have := (ih x (i + 1)).1; have := h.inflow_nonneg n x
        positivity
      · have := (ih x (i - 1)).1; have := (ih x (i + 1)).1
        positivity
    · intro hi hix
      rw [excursionMass]
      split_ifs with hc hx
      · exact hprof _ x i hi
      · obtain ⟨hl, hc⟩ := not_or.1 hc
        obtain ⟨h1, h2⟩ := not_or.1 hc
        rw [(h.persist n hl).1, (h.persist n hl).2]
        subst hx
        have a1 := mul_le_mul_of_nonneg_left ((ih i (i - 1)).2 (by lia) (by lia)) hu
        have a2 : excursionMass δ ℓ g last n i (i + 1) = 0 :=
          excursionMass_eq_zero n i (i + 1) (Or.inr (by lia)) h.persist
        have a3 : inflow δ ℓ g n i = excursionDown δ *
            (g n i * (1 - Real.exp (ℓ n * δ) / Real.exp (((i + 1 : ℤ) : ℝ) * δ))) := by
          unfold inflow excursionDown
          rw [lattice_succ]
          have := Real.exp_pos δ
          have := Real.exp_pos (i * δ)
          field_simp
        rw [a2, a3, ← excursion_profile δ (Real.exp (ℓ n * δ)) i]
        linarith
      · obtain ⟨hl, hc⟩ := not_or.1 hc
        obtain ⟨h1, h2⟩ := not_or.1 hc
        rw [(h.persist n hl).1, (h.persist n hl).2]
        have a1 := mul_le_mul_of_nonneg_left ((ih x (i - 1)).2 (by lia) (by lia)) hu
        have a2 := mul_le_mul_of_nonneg_left ((ih x (i + 1)).2 (by lia) (by lia)) hd
        rw [← excursion_profile δ (Real.exp (ℓ n * δ)) i]
        linarith

/-- An excursion that carries mass started at a place where the weight does not vanish. -/
theorem WalkInput.excursionMass_support (h : WalkInput ϖ δ N k ℓ g last R) {n : ℕ} {x i : ℤ}
    (he : excursionMass δ ℓ g last n x i ≠ 0) : ℓ n < i ∧ i ≤ x ∧ g n x ≠ 0 := by
  have h1 : ¬ (i ≤ ℓ n ∨ x < i) := fun hc => he (excursionMass_eq_zero n x i hc h.persist)
  obtain ⟨h1, h2⟩ := not_or.1 h1
  refine ⟨by lia, by lia, fun hg => he ?_⟩
  have := h.excursionMass_bounds n x i
  have h3 := this.2 (by lia) (by lia)
  rw [hg, zero_mul] at h3
  exact le_antisymm h3 this.1

/-- The excursions at one place carry no more mass than the walk moves from there in one step. This
is where the budget is used. -/
theorem WalkInput.sum_excursionMass_le (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (i : ℤ) :
    ∑ x ∈ Icc i R, excursionMass δ ℓ g last n x i ≤
      (upProb ϖ δ + downProb ϖ δ) * latticeLaw ϖ δ n i := by
  by_cases hi : ℓ n < i
  · refine le_trans ?_ (h.budget n i hi)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [mul_comm]
    exact (h.excursionMass_bounds n x i).2 hi.le (Finset.mem_Icc.1 hx).1
  · rw [Finset.sum_eq_zero fun x _ =>
      excursionMass_eq_zero n x i (Or.inl (not_lt.1 hi)) h.persist]
    exact mul_nonneg h.step_eq.1 (h.latticeLaw_nonneg n i)

/-- The mass that stays in place is enough for the excursions that start. -/
theorem WalkInput.inflow_le (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (x : ℤ) :
    inflow δ ℓ g n x ≤ stayProb ϖ δ * latticeLaw ϖ δ n x := by
  have hq := h.latticeLaw_nonneg n x
  have hπ := h.step_eq.2.2.2
  by_cases hg : g n x = 0
  · simp only [inflow, hg, zero_mul, zero_div]
    exact mul_nonneg (by linarith [h.move_le]) hq
  obtain ⟨h1, h2, -⟩ := h.weight_support n x hg
  have hb := h.budget n x h1
  have h0 := h.weight_nonneg n x
  have hz := Real.exp_pos (x * δ)
  have he := Real.exp_pos δ
  have hr : 0 ≤ 1 - Real.exp (ℓ n * δ) / Real.exp (x * δ) :=
    sub_nonneg.2 ((div_le_one hz).2 (h.exp_le h1.le))
  have s1 : g n x ≤ ∑ x' ∈ Icc x R, g n x' :=
    Finset.single_le_sum (f := fun x' => g n x') (fun x' _ => h.weight_nonneg n x')
      (Finset.mem_Icc.2 ⟨le_rfl, h2⟩)
  have s2 : inflow δ ℓ g n x ≤ (1 - Real.exp (ℓ n * δ) / Real.exp (x * δ)) * g n x := by
    have h3 := h.exp_le (show ℓ n + 1 ≤ x by lia)
    rw [lattice_succ] at h3
    unfold inflow
    rw [lattice_succ, div_le_iff₀ (by positivity)]
    have : (1 - Real.exp (ℓ n * δ) / Real.exp (x * δ)) * g n x *
        (Real.exp (x * δ) * (1 + Real.exp δ)) =
        g n x * ((Real.exp (x * δ) - Real.exp (ℓ n * δ)) * (1 + Real.exp δ)) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith) h0
  calc _ ≤ _ := s2
    _ ≤ _ := mul_le_mul_of_nonneg_left s1 hr
    _ ≤ _ := hb
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [h.move_le]) hq

end

/-! ## The step probabilities of the chain -/

section
variable (ϖ δ : ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (R : ℤ)

/-- The mass at `i` that is in no excursion. -/
def slowMass (n : ℕ) (i : ℤ) : ℝ :=
  latticeLaw ϖ δ n i - ∑ x ∈ Icc i R, excursionMass δ ℓ g last n x i

/-- The part of `slowMass` that moves in step `n`. -/
def slowMoving (n : ℕ) (i : ℤ) : ℝ :=
  (upProb ϖ δ + downProb ϖ δ) * latticeLaw ϖ δ n i -
    ∑ x ∈ Icc i R, excursionMass δ ℓ g last n x i

/-- The probability that the chain moves at `i` when it is in no excursion. -/
def slowProb (n : ℕ) (i : ℤ) : ℝ :=
  slowMoving ϖ δ ℓ g last R n i / slowMass ϖ δ ℓ g last R n i

/-- The mass that is in no excursion before step `n` and is at `j` after its move. -/
def slowArrival (n : ℕ) (j : ℤ) : ℝ :=
  stayProb ϖ δ * latticeLaw ϖ δ n j + excursionUp δ * slowMoving ϖ δ ℓ g last R n (j - 1) +
    excursionDown δ * slowMoving ϖ δ ℓ g last R n (j + 1)

open Classical in
/-- The probability that an excursion starts at `j` after the move of step `n`. -/
def startProb (n : ℕ) (j : ℤ) : ℝ :=
  if last n then 0 else inflow δ ℓ g n j / slowArrival ϖ δ ℓ g last R n j

end

section
variable {ϖ δ : ℝ} {N : ℕ} {k : ℕ → ℝ} {ℓ : ℕ → ℤ} {g : ℕ → ℤ → ℝ} {last : ℕ → Prop} {R : ℤ}

theorem WalkInput.slowMoving_nonneg (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (i : ℤ) :
    0 ≤ slowMoving ϖ δ ℓ g last R n i := sub_nonneg.2 (h.sum_excursionMass_le n i)

theorem WalkInput.slowMoving_le (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (i : ℤ) :
    slowMoving ϖ δ ℓ g last R n i ≤ slowMass ϖ δ ℓ g last R n i := by
  have := mul_le_mul_of_nonneg_right h.move_le (h.latticeLaw_nonneg n i)
  have := h.latticeLaw_nonneg n i
  unfold slowMoving slowMass; linarith

theorem WalkInput.slowProb_mem (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (i : ℤ) :
    0 ≤ slowProb ϖ δ ℓ g last R n i ∧ slowProb ϖ δ ℓ g last R n i ≤ 1 := by
  have h1 := h.slowMoving_nonneg n i
  have h2 := h.slowMoving_le n i
  exact ⟨div_nonneg h1 (h1.trans h2), div_le_one_of_le₀ h2 (h1.trans h2)⟩

theorem WalkInput.slowProb_mul (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (i : ℤ) :
    slowProb ϖ δ ℓ g last R n i * slowMass ϖ δ ℓ g last R n i = slowMoving ϖ δ ℓ g last R n i := by
  by_cases h0 : slowMass ϖ δ ℓ g last R n i = 0
  · have h1 := h.slowMoving_nonneg n i
    have h2 := h.slowMoving_le n i
    rw [h0, mul_zero]; linarith
  · exact div_mul_cancel₀ _ h0

theorem WalkInput.inflow_le_arrival (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    inflow δ ℓ g n j ≤ slowArrival ϖ δ ℓ g last R n j := by
  have h1 := mul_nonneg (excursionUp_nonneg δ) (h.slowMoving_nonneg n (j - 1))
  have h2 := mul_nonneg (excursionDown_nonneg δ) (h.slowMoving_nonneg n (j + 1))
  have h3 := h.inflow_le n j
  unfold slowArrival; linarith

theorem WalkInput.arrival_nonneg (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    0 ≤ slowArrival ϖ δ ℓ g last R n j :=
  (h.inflow_nonneg n j).trans (h.inflow_le_arrival n j)

theorem WalkInput.startProb_mem (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    0 ≤ startProb ϖ δ ℓ g last R n j ∧ startProb ϖ δ ℓ g last R n j ≤ 1 := by
  unfold startProb
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (h.inflow_nonneg n j) (h.arrival_nonneg n j),
      div_le_one_of_le₀ (h.inflow_le_arrival n j) (h.arrival_nonneg n j)⟩

open Classical in
theorem WalkInput.startProb_mul (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    slowArrival ϖ δ ℓ g last R n j * startProb ϖ δ ℓ g last R n j =
      if last n then 0 else inflow δ ℓ g n j := by
  unfold startProb
  split_ifs
  · exact mul_zero _
  · by_cases h0 : slowArrival ϖ δ ℓ g last R n j = 0
    · have h1 := h.inflow_nonneg n j
      have h2 := h.inflow_le_arrival n j
      rw [h0, zero_mul]; linarith
    · exact mul_div_cancel₀ _ h0

/-- The next lattice law is the mass that arrives outside and inside the excursions. -/
theorem WalkInput.latticeLaw_succ (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    latticeLaw ϖ δ (n + 1) j = slowArrival ϖ δ ℓ g last R n j +
      excursionUp δ * ∑ x ∈ Icc (j - 1) R, excursionMass δ ℓ g last n x (j - 1) +
      excursionDown δ * ∑ x ∈ Icc (j + 1) R, excursionMass δ ℓ g last n x (j + 1) := by
  obtain ⟨-, h2, h3, -⟩ := h.step_eq
  rw [latticeLaw]
  unfold slowArrival slowMoving
  linear_combination latticeLaw ϖ δ n (j - 1) * h2 + latticeLaw ϖ δ n (j + 1) * h3

theorem WalkInput.arrival_le (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (j : ℤ) :
    slowArrival ϖ δ ℓ g last R n j ≤ latticeLaw ϖ δ (n + 1) j := by
  rw [h.latticeLaw_succ n j]
  have h1 := mul_nonneg (excursionUp_nonneg δ) (Finset.sum_nonneg fun x (_ : x ∈ Icc (j - 1) R) =>
    (h.excursionMass_bounds n x (j - 1)).1)
  have h2 := mul_nonneg (excursionDown_nonneg δ) (Finset.sum_nonneg fun x (_ : x ∈ Icc (j + 1) R) =>
    (h.excursionMass_bounds n x (j + 1)).1)
  linarith

end

end AmericanCallFullSurfaceMinimaxFactor
