/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallFullSurfaceMinimaxFactor.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# The objects used to build the models

The two model constructions share a strike curve, a lattice walk and a class of laws of paths indexed by
the dyadic times. This file defines them. Variance time is `v = σ ^ 2 * s`.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## The strike curve in variance time -/

/-- For `v > 0`, the density at `u` of the normal law with mean `-v / 2` and variance `v`. This is
the law of the logarithm of the price at variance time `v`. -/
def logDensity (v u : ℝ) : ℝ :=
  (√(2 * Real.pi * v))⁻¹ * Real.exp (-(u + v / 2) ^ 2 / (2 * v))

/-- `K` is the strike curve of the price `c` in variance time, `y v` is the lower end of the excursions
at variance time `v`, and `Θ v` is twice their rate. The field `budget` says that the excursions need no
more movement than the diffusion of the price supplies. -/
structure IsStrikeCurve (c : ℝ) (K y Θ : ℝ → ℝ) : Prop where
  y_pos : ∀ v, 0 < v → 0 < y v
  y_lt : ∀ v, 0 < v → y v < K v
  rate_pos : ∀ v, 0 < v → 0 < Θ v
  continuousOn_y : ContinuousOn y (Set.Ioi 0)
  continuousOn_rate : ContinuousOn Θ (Set.Ioi 0)
  hasDerivAt : ∀ v, 0 < v → HasDerivAt K (Θ v * (K v - y v) / 2) v
  budget : ∀ v, 0 < v → ∀ u,
    (1 - y v * Real.exp (-u)) * Θ v * ∫ r in Set.Ioi (max u (Real.log (K v))), logDensity v r ≤
      logDensity v u
  price : ∀ (σ : ℝ) (s : ℝ≥0), 0 < σ → 0 < s → bsCall σ s (K (σ ^ 2 * s)) = c

/-! ## The lattice walk

The walk lives on the points `exp (i * δ)`. In one step it moves by one place with a probability close
to `ϖ`, and one step takes the variance time `ϖ * δ ^ 2`. -/

/-- The normalising constant of the step probabilities. -/
def stepNorm (ϖ δ : ℝ) : ℝ := (1 - ϖ + ϖ * Real.cosh (δ / 2))⁻¹

/-- The probability of a step up. -/
def upProb (ϖ δ : ℝ) : ℝ := stepNorm ϖ δ * ϖ * Real.exp (-(δ / 2)) / 2

/-- The probability of a step down. -/
def downProb (ϖ δ : ℝ) : ℝ := stepNorm ϖ δ * ϖ * Real.exp (δ / 2) / 2

/-- The probability of no move. -/
def stayProb (ϖ δ : ℝ) : ℝ := stepNorm ϖ δ * (1 - ϖ)

/-- The law of the position after `n` steps, started from `0`. -/
def latticeLaw (ϖ δ : ℝ) : ℕ → ℤ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | n + 1, i => upProb ϖ δ * latticeLaw ϖ δ n (i - 1) + stayProb ϖ δ * latticeLaw ϖ δ n i +
      downProb ϖ δ * latticeLaw ϖ δ n (i + 1)

/-- What the walk with excursions needs: strikes `k`, lower ends `exp (ℓ n * δ)`, excursion weights
`g n x`, and the steps `last` at whose end every excursion is stopped. The field `budget` is the
discrete form of the budget of the strike curve. -/
structure WalkInput (ϖ δ : ℝ) (N : ℕ) (k : ℕ → ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ)
    (last : ℕ → Prop) (R : ℤ) : Prop where
  laziness_pos : 0 < ϖ
  mesh_pos : 0 < δ
  move_le : upProb ϖ δ + downProb ϖ δ ≤ 1 / 2
  strike_mono : Monotone k
  low_le : ∀ n, Real.exp (ℓ n * δ) ≤ k n
  weight_nonneg : ∀ n x, 0 ≤ g n x
  weight_support : ∀ n x, g n x ≠ 0 → ℓ n < x ∧ x ≤ R ∧ k (n + 1) ≤ Real.exp (x * δ)
  persist : ∀ n, ¬ last n → ℓ (n + 1) = ℓ n ∧ g (n + 1) = g n
  budget : ∀ n i, ℓ n < i → (1 - Real.exp (ℓ n * δ) / Real.exp (i * δ)) *
    ∑ x ∈ Finset.Icc i R, g n x ≤ (upProb ϖ δ + downProb ϖ δ) * latticeLaw ϖ δ n i
  steps_pos : 0 < N
  last_end : last (N - 1)

open Classical in
/-- A bound for the mean loss of the potential in step `n`. -/
def walkError (ϖ δ : ℝ) (k : ℕ → ℝ) (ℓ : ℕ → ℤ) (g : ℕ → ℤ → ℝ) (last : ℕ → Prop) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc (-((n : ℤ) + 1)) ((n : ℤ) + 1), if k n < Real.exp (i * δ) then
      max (latticeLaw ϖ δ (n + 1) i * (k (n + 1) - k n) -
        if last n then 0 else g n i * (k (n + 1) - Real.exp (ℓ n * δ)) * Real.tanh (δ / 2)) 0
      else 0) +
    (upProb ϖ δ + downProb ϖ δ) * (k (n + 1) - k n) +
    if last n then (upProb ϖ δ + downProb ϖ δ) * k (n + 1) else 0

/-! ## Laws of paths on the dyadic times -/

/-- The dyadic times. -/
abbrev Dyadic₀ : Type := {d : ℝ≥0 // ∃ m j : ℕ, d = (j : ℝ≥0) / 2 ^ m}

instance countable_dyadic : Countable Dyadic₀ := by
  refine Set.Countable.to_subtype (s := {d : ℝ≥0 | ∃ m j : ℕ, d = (j : ℝ≥0) / 2 ^ m}) ?_
  refine (Set.countable_range fun p : ℕ × ℕ => (p.2 : ℝ≥0) / 2 ^ p.1).mono ?_
  rintro _ ⟨m, j, rfl⟩; exact ⟨(m, j), rfl⟩

/-- The events that depend only on the path up to time `d`. -/
@[instance_reducible] def pathAlg (d : Dyadic₀) : MeasurableSpace (Dyadic₀ → ℝ) :=
  ⨆ (e : Dyadic₀) (_ : e ≤ d), MeasurableSpace.comap (fun x : Dyadic₀ → ℝ => x e) inferInstance

/-- Under the law `Q` of a path, the coordinates are integrable and form a martingale. -/
def IsMartingaleLaw (Q : Measure (Dyadic₀ → ℝ)) : Prop :=
  (∀ d, Integrable (fun x : Dyadic₀ → ℝ => x d) Q) ∧
  ∀ d e : Dyadic₀, d ≤ e → ∀ ξ : (Dyadic₀ → ℝ) → ℝ, Measurable[pathAlg d] ξ →
    (∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) → ∫ x, (x e - x d) * ξ x ∂Q = 0

/-- Under the law `Q` of a path, a call on the coordinates with strike curve `κ` is worth at most
`C` for every randomised exercise at finitely many dyadic times in `[a, b]`. The number `ρ i` is the
probability, given the path, that exercise takes place with the index `i`, at the time `s i`.
Different indices may have the same time, and with the remaining probability there is no exercise.
-/
def IsExerciseBound (κ : ℝ≥0 → ℝ) (a b : ℝ≥0) (C : ℝ) (Q : Measure (Dyadic₀ → ℝ)) : Prop :=
  ∀ (M : ℕ) (s : Fin M → Dyadic₀) (ρ : Fin M → (Dyadic₀ → ℝ) → ℝ), Monotone s →
    (∀ i, a ≤ (s i).1 ∧ (s i).1 ≤ b) → (∀ i, Measurable[pathAlg (s i)] (ρ i)) →
    (∀ i x, 0 ≤ ρ i x) → (∀ x, ∑ i, ρ i x ≤ 1) →
    ∑ i, ∫ x, max (x (s i) - κ (s i).1) 0 * ρ i x ∂Q ≤ C

end AmericanCallFullSurfaceMinimaxFactor
