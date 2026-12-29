/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.WalkChain
public import AmericanCallFullSurfaceMinimaxFactor.WalkMass

/-!
# The chain of the lattice walk with excursions

The state of the chain is a pair: the excursion it is in, if any, and its position. Outside an
excursion the chain moves with the probability `slowProb` and then may start an excursion. In an
excursion that started at `x` it moves in every step, until it reaches `x + 1` or the lower end `ℓ
n`, or until the excursion is stopped. `WalkInput.exists_chain` gives the chain on a probability
space, and `IsExcursionChain.law` finds its law: the position has the law `latticeLaw`, and the
excursions have the masses `excursionMass`.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory Finset

/-! ## The transition of the chain -/

/-- The mean of `G` after one move from `i`, when the chain moves with probability `a`. -/
def moveMean (δ a : ℝ) (G : ℤ → ℝ) (i : ℤ) : ℝ :=
  (1 - a) * G i + a * (excursionUp δ * G (i + 1) + excursionDown δ * G (i - 1))

open Classical in
/-- The state of the excursion after the chain has moved to `j` in step `n`. The value `none` means
that the chain is in no excursion, and `some x` that it is in an excursion that started at `x`. The
argument `b` says whether an excursion may start. -/
def nextType (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (n : ℕ) (τ : Option ℤ) (j : ℤ)
    (b : Bool) : Option ℤ :=
  match τ with
  | none => if b = true ∧ ¬ last n ∧ g n j ≠ 0 then some j else none
  | some x => if last n ∨ j ≤ ℓ n ∨ x < j then none else some x

section
variable (ϖ δ : ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (R : ℤ)

/-- The mean of `f` after the switch at `j` in step `n`. -/
def switchMean (n : ℕ) (τ : Option ℤ) (j : ℤ) (f : Option ℤ × ℤ → ℝ) : ℝ :=
  match τ with
  | none => startProb ϖ δ ℓ g last R n j * f (nextType ℓ g last n none j true, j) +
      (1 - startProb ϖ δ ℓ g last R n j) * f (nextType ℓ g last n none j false, j)
  | some x => f (nextType ℓ g last n (some x) j false, j)

/-- The probability of a move from the state `s` in step `n`. In an excursion the chain always
moves. -/
def moveRate (n : ℕ) (s : Option ℤ × ℤ) : ℝ :=
  match s.1 with
  | none => slowProb ϖ δ ℓ g last R n s.2
  | some _ => 1

/-- The chain of the lattice walk with excursions: `X n` holds the excursion and the position after
`n` steps, and `F n` is the information after `n` steps. -/
structure IsExcursionChain {Ω : Type} {m : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℕ → Ω → Option ℤ × ℤ) (F : ℕ → MeasurableSpace Ω) : Prop where
  le : ∀ n, F n ≤ m
  mono : Monotone F
  init : ∀ ω, X 0 ω = (none, 0)
  step : ∀ n ω, ∃ j b, |j - (X n ω).2| ≤ 1 ∧ X (n + 1) ω = (nextType ℓ g last n (X n ω).1 j b, j)
  measurable : ∀ n (α : Type) (_ : MeasurableSpace α) (f : Option ℤ × ℤ → α),
    Measurable[F n] fun ω => f (X n ω)
  integrable : ∀ n (A : Ω → ℝ), Measurable[F n] A → Integrable A P
  markov : ∀ n (A : Ω → ℝ) (f : Option ℤ × ℤ → ℝ), Measurable[F n] A →
    ∫ ω, A ω * f (X (n + 1) ω) ∂P = ∫ ω, A ω * moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (fun j => switchMean ϖ δ ℓ g last R n (X n ω).1 j f) (X n ω).2 ∂P

end

section
variable {ϖ δ : ℝ} {N : ℕ} {k : ℕ → ℝ} {ℓ : ℕ → ℤ} {g : ℕ → ℤ → ℝ} {last : ℕ → Prop} {R : ℤ}

theorem WalkInput.moveRate_mem (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (s : Option ℤ × ℤ) :
    0 ≤ moveRate ϖ δ ℓ g last R n s ∧ moveRate ϖ δ ℓ g last R n s ≤ 1 := by
  obtain ⟨_ | x, i⟩ := s
  · exact h.slowProb_mem n i
  · exact ⟨zero_le_one, le_rfl⟩

/-- The chain exists: each step picks one of three moves and one of two switches. -/
theorem WalkInput.exists_chain (h : WalkInput ϖ δ N k ℓ g last R) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ℕ → Ω → Option ℤ × ℤ) (F : ℕ → MeasurableSpace Ω),
      IsExcursionChain ϖ δ ℓ g last R P X F := by
  let mv : Fin 3 → ℤ := ![0, 1, -1]
  let mw : ℝ → Fin 3 → ℝ := fun a => ![1 - a, a * excursionUp δ, a * excursionDown δ]
  let sp : ℕ → Option ℤ → ℤ → ℝ := fun n τ j =>
    match τ with
    | none => startProb ϖ δ ℓ g last R n j
    | some _ => 0
  have hsp : ∀ n τ j, 0 ≤ sp n τ j ∧ sp n τ j ≤ 1 := by
    rintro n (_ | x) j
    · exact h.startProb_mem n j
    · exact ⟨le_rfl, zero_le_one⟩
  let w : ℕ → Option ℤ × ℤ → Fin 3 × Bool → ℝ := fun n s b =>
    mw (moveRate ϖ δ ℓ g last R n s) b.1 *
      (if b.2 = true then sp n s.1 (s.2 + mv b.1) else 1 - sp n s.1 (s.2 + mv b.1))
  let next : ℕ → Option ℤ × ℤ → Fin 3 × Bool → Option ℤ × ℤ := fun n s b =>
    (nextType ℓ g last n s.1 (s.2 + mv b.1) b.2, s.2 + mv b.1)
  have hw0 : ∀ n s b, 0 ≤ w n s b := by
    rintro n s ⟨b, c⟩
    have h1 := h.moveRate_mem n s
    have h2 := hsp n s.1 (s.2 + mv b)
    refine mul_nonneg ?_ (by dsimp only; split_ifs <;> linarith)
    have hu := excursionUp_nonneg δ
    have hd := excursionDown_nonneg δ
    fin_cases b
    · exact sub_nonneg.2 h1.2
    · exact mul_nonneg h1.1 hu
    · exact mul_nonneg h1.1 hd
  have hw1 : ∀ n s, ∑ b, w n s b = 1 := by
    intro n s
    have := excursion_add δ
    simp only [w, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, mw,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true, Bool.false_eq_true,
      ite_false]
    linear_combination moveRate ϖ δ ℓ g last R n s * this
  obtain ⟨Ω, m, P, hP, X, F, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_finite_branch_chain (none, (0 : ℤ)) w hw0 hw1 next
  refine ⟨Ω, m, P, hP, X, F, h1, h2, h3, fun n ω => ?_, h5, h6, fun n A f hA => ?_⟩
  · obtain ⟨⟨b, c⟩, hb⟩ := h4 n ω
    refine ⟨(X n ω).2 + mv b, c, ?_, hb⟩
    fin_cases b <;> simp [mv]
  · rw [h7 n A f hA]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    dsimp only
    congr 1
    obtain ⟨_ | x, i⟩ := X n ω
    · simp only [w, next, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, mw, mv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true, Bool.false_eq_true,
        ite_false, moveMean, switchMean, sp, add_zero, ← sub_eq_add_neg]
      ring
    · simp only [w, next, Fintype.sum_prod_type, Fin.sum_univ_three, Fintype.sum_bool, mw, mv,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true, Bool.false_eq_true,
        ite_false, moveMean, switchMean, sp, add_zero, ← sub_eq_add_neg]
      ring

variable {Ω : Type} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → Option ℤ × ℤ}
  {F : ℕ → MeasurableSpace Ω}

/-- On every path, an excursion that started at `x` stays above its lower end and not above `x`. -/
theorem IsExcursionChain.state (hX : IsExcursionChain ϖ δ ℓ g last R P X F)
    (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) (ω : Ω) :
    |(X n ω).2| ≤ n ∧ ∀ x, (X n ω).1 = some x → ℓ n < (X n ω).2 ∧ (X n ω).2 ≤ x ∧ g n x ≠ 0 := by
  induction n with
  | zero => rw [hX.init]; simp
  | succ n ih =>
    obtain ⟨j, b, hj, hb⟩ := hX.step n ω
    rw [hb]
    refine ⟨?_, fun x hx => ?_⟩
    · have := abs_le.1 hj; have := abs_le.1 ih.1
      push_cast; exact abs_le.2 ⟨by lia, by lia⟩
    · dsimp only at hx ⊢
      cases hτ : (X n ω).1 with
      | none =>
        rw [hτ, nextType] at hx
        split_ifs at hx with hc
        cases hx
        obtain ⟨h1, h2⟩ := h.persist n hc.2.1
        rw [h1, h2]
        exact ⟨(h.weight_support n j hc.2.2).1, le_rfl, hc.2.2⟩
      | some x' =>
        rw [hτ, nextType] at hx
        split_ifs at hx with hc
        cases hx
        obtain ⟨hl, hc⟩ := not_or.1 hc
        obtain ⟨hc1, hc2⟩ := not_or.1 hc
        obtain ⟨h1, h2⟩ := h.persist n hl
        rw [h1, h2]
        exact ⟨not_le.1 hc1, not_lt.1 hc2, (ih.2 x hτ).2.2⟩

/-! ## The law of the chain -/

open Classical in
/-- The law of the chain after `n` steps: the position has the lattice law, and the excursions have
the masses `excursionMass`. -/
def HasChainLaw (ϖ δ : ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (P : Measure Ω)
    (X : ℕ → Ω → Option ℤ × ℤ) (n : ℕ) : Prop :=
  (∀ i, ∫ ω, (if (X n ω).2 = i then (1 : ℝ) else 0) ∂P = latticeLaw ϖ δ n i) ∧
  ∀ x i, ∫ ω, (if X n ω = (some x, i) then (1 : ℝ) else 0) ∂P = excursionMass δ ℓ g last n x i

/-- The mean of a function of the state at a given position, from the law of the chain. -/
theorem IsExcursionChain.integral_at (hX : IsExcursionChain ϖ δ ℓ g last R P X F)
    (h : WalkInput ϖ δ N k ℓ g last R) {n : ℕ} (hL : HasChainLaw ϖ δ ℓ g last P X n) (i : ℤ)
    (f : Option ℤ × ℤ → ℝ) :
    ∫ ω, (if (X n ω).2 = i then f (X n ω) else 0) ∂P = latticeLaw ϖ δ n i * f (none, i) +
      ∑ x ∈ Icc i R, excursionMass δ ℓ g last n x i * (f (some x, i) - f (none, i)) := by
  classical
  have hint : ∀ f : Option ℤ × ℤ → ℝ, Integrable (fun ω => f (X n ω)) P := fun f =>
    hX.integrable n _ (hX.measurable n ℝ _ f)
  have hpt : ∀ ω, (if (X n ω).2 = i then f (X n ω) else 0) =
      (if (X n ω).2 = i then (1 : ℝ) else 0) * f (none, i) +
        ∑ x ∈ Icc i R, (if X n ω = (some x, i) then (1 : ℝ) else 0) *
          (f (some x, i) - f (none, i)) := by
    intro ω
    have hs := (hX.state h n ω).2
    generalize X n ω = s at hs
    obtain ⟨_ | x, j⟩ := s
    · by_cases hj : j = i <;> simp [hj]
    · by_cases hj : j = i
      · subst hj
        obtain ⟨-, h2, h3⟩ := hs x rfl
        have h4 := (h.weight_support n x h3).2.1
        simp only [ite_true, one_mul, Prod.mk.injEq, Option.some.injEq, and_true]
        rw [Finset.sum_eq_single x (fun x' _ hne => by simp [Ne.symm hne])
          (fun hx => absurd (Finset.mem_Icc.2 ⟨h2, h4⟩) hx)]
        simp
      · simp [hj]
  simp_rw [hpt]
  rw [integral_add ((hint fun s => if s.2 = i then (1 : ℝ) else 0).mul_const _)
    (integrable_finsetSum _ fun x _ =>
      (hint fun s => if s = (some x, i) then (1 : ℝ) else 0).mul_const _),
    integral_mul_const, integral_finsetSum _ fun x _ =>
      (hint fun s => if s = (some x, i) then (1 : ℝ) else 0).mul_const _, hL.1]
  simp_rw [integral_mul_const, hL.2]

/-- The mean over the moves that arrive at `j`. All three later uses of the law of the chain, the
next positions, the next excursions and the loss of the potential, are cases of this formula. -/
theorem IsExcursionChain.integral_arrival (hX : IsExcursionChain ϖ δ ℓ g last R P X F)
    (h : WalkInput ϖ δ N k ℓ g last R) {n : ℕ} (hL : HasChainLaw ϖ δ ℓ g last P X n) (j : ℤ)
    (Φ : Option ℤ → ℝ) :
    ∫ ω, moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (fun j' => if j' = j then Φ (X n ω).1 else 0) (X n ω).2 ∂P =
    Φ none * slowArrival ϖ δ ℓ g last R n j +
      excursionUp δ * ∑ x ∈ Icc (j - 1) R, excursionMass δ ℓ g last n x (j - 1) * Φ (some x) +
      excursionDown δ * ∑ x ∈ Icc (j + 1) R, excursionMass δ ℓ g last n x (j + 1) * Φ (some x) := by
  classical
  have hint : ∀ f : Option ℤ × ℤ → ℝ, Integrable (fun ω => f (X n ω)) P := fun f =>
    hX.integrable n _ (hX.measurable n ℝ _ f)
  let f₁ : Option ℤ × ℤ → ℝ := fun s => (1 - moveRate ϖ δ ℓ g last R n s) * Φ s.1
  let f₂ : Option ℤ × ℤ → ℝ := fun s => moveRate ϖ δ ℓ g last R n s * Φ s.1
  have hpt : ∀ ω, moveMean δ (moveRate ϖ δ ℓ g last R n (X n ω))
      (fun j' => if j' = j then Φ (X n ω).1 else 0) (X n ω).2 =
      (if (X n ω).2 = j then f₁ (X n ω) else 0) +
        excursionUp δ * (if (X n ω).2 = j - 1 then f₂ (X n ω) else 0) +
        excursionDown δ * (if (X n ω).2 = j + 1 then f₂ (X n ω) else 0) := by
    intro ω
    have e1 : ((X n ω).2 + 1 = j) = ((X n ω).2 = j - 1) := propext (by lia)
    have e2 : ((X n ω).2 - 1 = j) = ((X n ω).2 = j + 1) := propext (by lia)
    simp only [moveMean, e1, e2, f₁, f₂, mul_ite, mul_zero]
    split_ifs <;> ring
  have i1 := hint fun s => if s.2 = j then f₁ s else 0
  have i2 := (hint fun s => if s.2 = j - 1 then f₂ s else 0).const_mul (excursionUp δ)
  have i3 := (hint fun s => if s.2 = j + 1 then f₂ s else 0).const_mul (excursionDown δ)
  have a1 : ∫ ω, (if (X n ω).2 = j then f₁ (X n ω) else 0) ∂P =
      Φ none * (stayProb ϖ δ * latticeLaw ϖ δ n j) := by
    rw [hX.integral_at h hL j f₁]
    simp only [f₁, moveRate, sub_self, zero_mul, zero_sub]
    rw [← Finset.sum_mul]
    have b1 := h.slowProb_mul n j
    have b2 := h.step_eq.2.2.2
    unfold slowMass slowMoving at b1
    linear_combination (-Φ none) * b1 - Φ none * latticeLaw ϖ δ n j * b2
  have a2 : ∀ i, ∫ ω, (if (X n ω).2 = i then f₂ (X n ω) else 0) ∂P =
      Φ none * slowMoving ϖ δ ℓ g last R n i +
        ∑ x ∈ Icc i R, excursionMass δ ℓ g last n x i * Φ (some x) := by
    intro i
    rw [hX.integral_at h hL i f₂]
    simp only [f₂, moveRate, one_mul, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have b1 := h.slowProb_mul n i
    unfold slowMass at b1
    linear_combination (Φ none) * b1
  simp_rw [hpt]
  refine ((integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2))).trans ?_
  rw [integral_const_mul, integral_const_mul, a1, a2, a2]
  unfold slowArrival
  ring

/-- The chain has the law `HasChainLaw` at every step. -/
theorem IsExcursionChain.law (hX : IsExcursionChain ϖ δ ℓ g last R P X F) [IsProbabilityMeasure P]
    (h : WalkInput ϖ δ N k ℓ g last R) (n : ℕ) : HasChainLaw ϖ δ ℓ g last P X n := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i => ?_, fun x i => ?_⟩
    · simp only [hX.init, latticeLaw, eq_comm (a := (0 : ℤ))]
      simp
    · simp [hX.init, excursionMass]
  | succ n ih =>
    have hone : Measurable[F n] fun _ : Ω => (1 : ℝ) := measurable_const
    refine ⟨fun j => ?_, fun x j => ?_⟩
    · have h1 := hX.markov n (fun _ => 1) (fun s => if s.2 = j then 1 else 0) hone
      have h2 : ∀ (τ : Option ℤ) (j' : ℤ), switchMean ϖ δ ℓ g last R n τ j'
          (fun s => if s.2 = j then 1 else 0) = if j' = j then (1 : ℝ) else 0 := by
        rintro (_ | x) j' <;> simp only [switchMean]
        ring
      simp only [one_mul, h2] at h1
      rw [h1, hX.integral_arrival h ih j fun _ => 1, h.latticeLaw_succ n j]
      simp
    · have h1 := hX.markov n (fun _ => 1) (fun s => if s = (some x, j) then 1 else 0) hone
      let Φ : Option ℤ → ℝ := fun τ => match τ with
        | none => startProb ϖ δ ℓ g last R n j *
            if nextType ℓ g last n none j true = some x then 1 else 0
        | some x' => if nextType ℓ g last n (some x') j false = some x then 1 else 0
      have h2 : ∀ (τ : Option ℤ) (j' : ℤ), switchMean ϖ δ ℓ g last R n τ j'
          (fun s => if s = (some x, j) then 1 else 0) = if j' = j then Φ τ else 0 := by
        rintro (_ | x') j'
        · by_cases hj : j' = j
          · subst hj; simp [switchMean, Φ, nextType]
          · simp [switchMean, hj]
        · by_cases hj : j' = j
          · subst hj; simp [switchMean, Φ]
          · simp [switchMean, hj]
      simp only [one_mul, h2] at h1
      rw [h1, hX.integral_arrival h ih j Φ, excursionMass]
      have h3 : Φ none * slowArrival ϖ δ ℓ g last R n j =
          if last n ∨ j ≤ ℓ n ∨ x < j then 0 else if j = x then inflow δ ℓ g n x else 0 := by
        have h4 := h.startProb_mul n j
        have h5 : g n j = 0 → inflow δ ℓ g n j = 0 := fun hg => by simp [inflow, hg]
        simp only [Φ, nextType, true_and]
        by_cases hl : last n
        · simp [hl]
        · rw [ite_eq_right hl] at h4
          by_cases hg : g n j = 0
          · rw [h5 hg] at h4
            by_cases hjx : j = x
            · subst hjx; simp [hg, h5 hg]
            · simp [hg, hjx]
          · have := (h.weight_support n j hg).1
            by_cases hjx : j = x
            · subst hjx
              have hc : ¬ (last n ∨ j ≤ ℓ n ∨ j < j) := by simp [hl, this]
              rw [ite_eq_right hc, ite_eq_left rfl, ← h4]
              simp [hl, hg, mul_comm]
            · simp [hl, hg, hjx]
      have h4 : ∀ i, ∑ x' ∈ Icc i R, excursionMass δ ℓ g last n x' i * Φ (some x') =
          if last n ∨ j ≤ ℓ n ∨ x < j then 0 else excursionMass δ ℓ g last n x i := by
        intro i
        have h5 : ∀ x', Φ (some x') = if x' = x then
            (if last n ∨ j ≤ ℓ n ∨ x < j then 0 else 1) else (0 : ℝ) := by
          intro x'
          simp only [Φ, nextType]
          by_cases hx : x' = x
          · subst hx; split_ifs <;> simp_all
          · split_ifs <;> simp_all
        simp_rw [h5, mul_ite, mul_zero]
        rw [Finset.sum_ite_eq' (Icc i R) x]
        by_cases hx : x ∈ Icc i R
        · simp [hx]
        · have : excursionMass δ ℓ g last n x i = 0 := by
            by_contra hne
            obtain ⟨-, h6, h7⟩ := h.excursionMass_support hne
            exact hx (Finset.mem_Icc.2 ⟨h6, (h.weight_support n x h7).2.1⟩)
          simp [hx, this]
      rw [h3, h4, h4]
      split_ifs <;> ring

end

end AmericanCallFullSurfaceMinimaxFactor
