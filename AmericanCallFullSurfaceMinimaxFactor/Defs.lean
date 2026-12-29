/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.Stopping

/-!
# American calls and the full Black-Scholes surface: definitions

The definitions of `Challenge.lean`, word for word, for use by the library.
-/

@[expose] public section

noncomputable section

namespace AmericanCallFullSurfaceMinimaxFactor

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ## The Black-Scholes surface

Time is a nonnegative real number, and the time axis of a model with horizon `T` is
`Set.Iic T = [0, T]`. The interest rate is zero. -/

/-- `mu_s`: the law of `exp (σ W_s - σ ^ 2 s / 2)` for a standard Brownian motion `W`. Here `W_s` is
normal with mean `0` and variance `s`. -/
def bsLaw (σ : ℝ) (s : ℝ≥0) : Measure ℝ :=
  (gaussianReal 0 s).map (fun x => Real.exp (σ * x - σ ^ 2 * s / 2))

/-- The Black-Scholes price of the European call with maturity `s` and strike `x`: the integral of
`(y - x)^+` against `mu_s`. The integral is finite, because `mu_s` has mean `1`. -/
def bsCall (σ : ℝ) (s : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ y, max (y - x) 0 ∂(bsLaw σ s)

/-- A *full-surface model* with volatility `σ` and horizon `T`: a filtered probability space with a
right-continuous martingale `price` on `[0, T]` whose value at **every** time `s` in `[0, T]` has the
Black-Scholes law `mu_s`. So all its European call prices, for all maturities in `[0, T]` and all
strikes, are those of Black and Scholes. The law at time `0` is the point mass at `1`, and every
`mu_s` is carried by the positive numbers, so `price` starts at `1` and is positive at each time,
almost surely. -/
structure FullSurfaceModel.{u} (σ : ℝ) (T : ℝ≥0) : Type (u + 1) where
  /-- the sample space -/
  Ω : Type u
  /-- its events -/
  mΩ : MeasurableSpace Ω
  /-- the pricing measure -/
  P : Measure Ω
  /-- the pricing measure is a probability measure -/
  isProb : IsProbabilityMeasure P
  /-- the information available at each time -/
  filtration : Filtration (Set.Iic T) mΩ
  /-- the martingale `M` -/
  price : Set.Iic T → Ω → ℝ
  /-- `M` is a martingale for the given filtration -/
  martingale : Martingale price filtration P
  /-- every path of `M` is right-continuous -/
  rightCts : ∀ (ω : Ω) (s : Set.Iic T),
    ContinuousWithinAt (fun r : Set.Iic T => price r ω) (Set.Ici s) s
  /-- `M_s` has the law `mu_s` for every `s` in `[0, T]` -/
  law : ∀ s : Set.Iic T, HasLaw (price s) (bsLaw σ (s : ℝ≥0)) P

/-- The class `J` of all full-surface models. Jumps are allowed. -/
def classJ.{u} (σ : ℝ) (T : ℝ≥0) : Set (FullSurfaceModel.{u} σ T) :=
  Set.univ

/-- The class `C` of the full-surface models in which every path is continuous. -/
def classC.{u} (σ : ℝ) (T : ℝ≥0) : Set (FullSurfaceModel.{u} σ T) :=
  {M | ∀ ω : M.Ω, Continuous fun s : Set.Iic T => M.price s ω}

/-! ## The American call with known cash dividends

There are `n` dividends and `n + 1` exercise dates `t 0 < t 1 < ... < t n = T`. The dates `t 0, ...,
t (n - 1)` are the dividend dates. The indices `0, ..., n` here are `1, ..., n + 1` in the text, so
`t 0` is `t_1` and `k 0` is `k_1`. The stock price is `M` plus the dividends still to be paid. -/

/-- The dividends still to be paid just before the exercise date with index `i`: the sum of `d j`
over the dividend indices `j ≥ i`. It includes the dividend paid at that date. It is `0` for the
last date. -/
def remainingDividends {n : ℕ} (d : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin n, if i ≤ j.castSucc then d j else 0

/-- `k_i = K - (d_i + ... + d_n)` for a dividend date, and `K` for the last date. -/
def effectiveStrike {n : ℕ} (K : ℝ) (d : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  K - remainingDividends d i

/-- The admissible strike vectors: `0 < k_1 < ... < k_{n+1}`. -/
def IsAdmissible {n : ℕ} (k : Fin (n + 1) → ℝ) : Prop :=
  0 < k 0 ∧ StrictMono k

/-- An exercise rule picks the index `ν ω` of an exercise date on each path, so that `t (ν ω)` is a
stopping time of the filtration. When the dates are distinct, these are exactly the stopping times
with values in the set of exercise dates. -/
def IsExerciseRule.{u} {Ω : Type u} {m : MeasurableSpace Ω} {T : ℝ≥0} {n : ℕ}
    (𝓕 : Filtration (Set.Iic T) m) (t : Fin (n + 1) → Set.Iic T) (ν : Ω → Fin (n + 1)) : Prop :=
  IsStoppingTime 𝓕 (fun ω => ((t (ν ω) : Set.Iic T) : WithTop (Set.Iic T)))

/-- `E[(M_τ - k_τ)^+]` for the exercise rule `ν`, where `τ = t (ν ω)` and `k_τ = k (ν ω)`. -/
def exerciseValue.{u} {Ω : Type u} {m : MeasurableSpace Ω} {T : ℝ≥0} {n : ℕ}
    (P : Measure Ω) (M : Set.Iic T → Ω → ℝ) (t : Fin (n + 1) → Set.Iic T)
    (k : Fin (n + 1) → ℝ) (ν : Ω → Fin (n + 1)) : ℝ :=
  ∫ ω, max (M (t (ν ω)) ω - k (ν ω)) 0 ∂P

/-- The American value `A = sup E[(M_τ - k_τ)^+]`, the supremum over all exercise rules. In a
full-surface model it is the supremum of a nonempty bounded set, because each exercise value is at most
the sum of the `n + 1` European prices. -/
def americanValue.{u} {Ω : Type u} {m : MeasurableSpace Ω} {T : ℝ≥0} {n : ℕ}
    (𝓕 : Filtration (Set.Iic T) m) (P : Measure Ω) (M : Set.Iic T → Ω → ℝ)
    (t : Fin (n + 1) → Set.Iic T) (k : Fin (n + 1) → ℝ) : ℝ :=
  sSup {a | ∃ ν : Ω → Fin (n + 1), IsExerciseRule 𝓕 t ν ∧ a = exerciseValue P M t k ν}

/-- The American value in a full-surface model, over the stopping times of its own filtration. -/
def FullSurfaceModel.value.{u} {σ : ℝ} {T : ℝ≥0} {n : ℕ} (M : FullSurfaceModel.{u} σ T)
    (t : Fin (n + 1) → Set.Iic T) (k : Fin (n + 1) → ℝ) : ℝ :=
  americanValue M.filtration M.P M.price t k

/-! ## The Black-Scholes American price -/

/-- The filtration generated on `[0, T]` by the process `W`. -/
def brownianFiltration.{u} {Ω : Type u} {m : MeasurableSpace Ω} (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ s, StronglyMeasurable (W s)) (T : ℝ≥0) : Filtration (Set.Iic T) m :=
  Filtration.natural (fun s : Set.Iic T => W (s : ℝ≥0)) (fun s => hW (s : ℝ≥0))

/-- `exp (σ W_s - σ ^ 2 s / 2)` for `s` in `[0, T]`. -/
def blackScholesPrice.{u} {Ω : Type u} (σ : ℝ) (W : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (s : Set.Iic T) (ω : Ω) : ℝ :=
  Real.exp (σ * W (s : ℝ≥0) ω - σ ^ 2 * ((s : ℝ≥0) : ℝ) / 2)

/-! ## Pricing rules and their worst-case factors

With `σ` and the dates fixed, every European price is fixed, so a rule based on European prices is a
function of the strike vector `k` alone. -/

/-- A *European-only rule*: a function of the strike vector that is positive on admissible vectors.
Its values on other vectors play no role. -/
def IsEuropeanRule {n : ℕ} (R : (Fin (n + 1) → ℝ) → ℝ) : Prop :=
  ∀ k, IsAdmissible k → 0 < R k

/-- `P_2`: the root-sum-square of the `n + 1` European prices. -/
def rootSumSquareRule (σ : ℝ) {T : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → Set.Iic T)
    (k : Fin (n + 1) → ℝ) : ℝ :=
  √(∑ i, bsCall σ (t i : ℝ≥0) (k i) ^ 2)

/-- `A_BS`: the American value of `exp (σ W_s - σ ^ 2 s / 2)` in the filtration generated by `W`. -/
def blackScholesRule.{u} (σ : ℝ) {T : ℝ≥0} {n : ℕ} (t : Fin (n + 1) → Set.Iic T)
    {Ω : Type u} {m : MeasurableSpace Ω} (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (hW : ∀ s, StronglyMeasurable (W s)) (k : Fin (n + 1) → ℝ) : ℝ :=
  americanValue (brownianFiltration W hW T) P (blackScholesPrice σ W T) t k

/-- `F_X(R)`: the supremum of `max (R(k) / A, A / R(k))` over all admissible `k` and all models in the
class `X`, as a number in `[0, ∞]`. For `σ > 0`, dates after time `0` and a European-only rule `R`, both
quotients are quotients of positive numbers. -/
def worstFactor.{u} {σ : ℝ} {T : ℝ≥0} {n : ℕ} (X : Set (FullSurfaceModel.{u} σ T))
    (t : Fin (n + 1) → Set.Iic T) (R : (Fin (n + 1) → ℝ) → ℝ) : ℝ≥0∞ :=
  ⨆ (k : Fin (n + 1) → ℝ) (_ : IsAdmissible k) (M : FullSurfaceModel.{u} σ T) (_ : M ∈ X),
    ENNReal.ofReal (max (R k / M.value t k) (M.value t k / R k))

/-- The supremum of the ratio of the American values of the same call in two models of the class `X`,
over all admissible `k` and all pairs of models, as a number in `[0, ∞]`. For `σ > 0` and dates after time
`0`, both values are positive. -/
def valueSpread.{u} {σ : ℝ} {T : ℝ≥0} (X : Set (FullSurfaceModel.{u} σ T)) {n : ℕ}
    (t : Fin (n + 1) → Set.Iic T) : ℝ≥0∞ :=
  ⨆ (k : Fin (n + 1) → ℝ) (_ : IsAdmissible k) (M : FullSurfaceModel.{u} σ T) (_ : M ∈ X)
    (M' : FullSurfaceModel.{u} σ T) (_ : M' ∈ X), ENNReal.ofReal (M.value t k / M'.value t k)

end AmericanCallFullSurfaceMinimaxFactor
