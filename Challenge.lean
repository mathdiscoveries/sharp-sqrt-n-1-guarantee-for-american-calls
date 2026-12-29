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
# European prices determine an American call only up to a sharp factor

The statements to be proved. An American call on a stock with `n ≥ 1` known cash dividends is exercised
just before a dividend or at maturity. The interest rate is zero. A model is any filtered probability
space with a right-continuous martingale whose law at every time is that of Black and Scholes, so all
European prices are fixed. The theorems say how far the American price can still vary, and how well a
rule based on the European prices can do. The proofs in this file are placeholders.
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

/-! ## The theorems

The exercise dates are `t 0 < ... < t n`, with `0 < t 0`. In the first four theorems the last date `t n` is
the horizon `T`. The next two theorems do not need this. -/

/-- **Main theorem.** Let `σ > 0` and `n ≥ 1`, let `0 < t_1 < ... < t_n < t_{n+1} = T`, and let `X` be the
class `J` of all full-surface models or the class `C` of those with continuous paths.

1. *Floor law.* If all `n + 1` European prices of an admissible `k` equal `c`, then the greatest lower
   bound of the American value over the models in `X` is `c`.
2. *Minimax factor.* `√(n + 1)` is the least value of `F_X(R)` over all European-only rules `R`.
3. It is attained by the root-sum-square rule `P_2`, which is a European-only rule.
4. The American values of one call in two models of `X` can differ by a factor arbitrarily close to
   `n + 1`, and by no more: the supremum of their ratio is `n + 1`.
5. *Black-Scholes rule.* For every standard Brownian motion `W`, the Black-Scholes American price
   `A_BS` is a European-only rule with `F_X(A_BS) = n + 1`. -/
theorem full_surface_minimax.{u, v} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (X : Set (FullSurfaceModel.{u} σ T)) (hX : X = classJ.{u} σ T ∨ X = classC.{u} σ T) :
    (∀ (k : Fin (n + 1) → ℝ) (c : ℝ), IsAdmissible k → (∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) →
      IsGLB ((fun M : FullSurfaceModel.{u} σ T => M.value t k) '' X) c) ∧
    IsLeast {F : ℝ≥0∞ | ∃ R : (Fin (n + 1) → ℝ) → ℝ, IsEuropeanRule R ∧ F = worstFactor X t R}
      (ENNReal.ofReal √((n : ℝ) + 1)) ∧
    (IsEuropeanRule (rootSumSquareRule σ t) ∧
      worstFactor X t (rootSumSquareRule σ t) = ENNReal.ofReal √((n : ℝ) + 1)) ∧
    valueSpread X t = (n : ℝ≥0∞) + 1 ∧
    (∀ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
      (hW : ∀ s, StronglyMeasurable (W s)), IsBrownianReal W P →
      IsEuropeanRule (blackScholesRule σ t P W hW) ∧
        worstFactor X t (blackScholesRule σ t P W hW) = (n : ℝ≥0∞) + 1) := by
  sorry

/-- **Exercise at any time.** Let `k` be admissible with all European prices equal to `c`, and let `κ s`
be the strike at which the European call with maturity `s` costs `c`, for `s` in `[t_1, T]`. For every
`ε > 0` there is a model with continuous paths in which `E[(M_τ - κ(τ))^+] ≤ c + ε` for every stopping
time `τ` with values in `[t_1, T]`. -/
theorem exercise_at_any_time.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c)
    (κ : Set.Iic T → ℝ) (hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M ∈ classC.{u} σ T, ∀ τ : M.Ω → Set.Iic T,
      IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
      (∀ ω, t 0 ≤ τ ω) →
      Integrable (fun ω => max (M.price (τ ω) ω - κ (τ ω)) 0) M.P ∧
        ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P ≤ c + ε := by
  sorry

/-- **Attainment with jumps.** Let `k`, `c` and `κ` be as in `exercise_at_any_time`. There is a
full-surface model in which `E[(M_τ - κ(τ))^+] = c` for every stopping time `τ` with values in
`[t_1, T]`. Its American value for the strikes `k` is exactly `c`. -/
theorem attainment_with_jumps.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c)
    (κ : Set.Iic T → ℝ) (hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) :
    ∃ M ∈ classJ.{u} σ T,
      (∀ τ : M.Ω → Set.Iic T,
        IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
        (∀ ω, t 0 ≤ τ ω) → ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c) ∧
      M.value t k = c := by
  sorry

/-- **No attainment with continuous paths.** Let `k`, `c` and `κ` be as in `exercise_at_any_time`. No
full-surface model whose paths are almost surely continuous has `E[(M_τ - κ(τ))^+] = c` for every
stopping time `τ` with values in `[t_1, T]`. In particular no model in the class `C` has this
property. -/
theorem no_attainment_with_continuous_paths.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (hn : 1 ≤ n) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (htT : (t (Fin.last n) : ℝ≥0) = T)
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c)
    (κ : Set.Iic T → ℝ) (hκ : ∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) :
    ¬ ∃ M : FullSurfaceModel.{u} σ T,
      (∀ᵐ ω ∂M.P, Continuous fun s : Set.Iic T => M.price s ω) ∧
      ∀ τ : M.Ω → Set.Iic T,
        IsStoppingTime M.filtration (fun ω => ((τ ω : Set.Iic T) : WithTop (Set.Iic T))) →
        (∀ ω, t 0 ≤ τ ω) → ∫ ω, max (M.price (τ ω) ω - κ (τ ω)) 0 ∂M.P = c := by
  sorry

/-- **The equal-price strike curve.** Let `k` be admissible with all European prices equal to `c`. For
every `s` in `[t_1, T]` there is exactly one real strike at which the European call with maturity `s`
costs `c`, and every curve `κ` of such strikes has `κ(t_i) = k_i` at each exercise date. -/
theorem equal_price_curve (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (k : Fin (n + 1) → ℝ) (hk : IsAdmissible k) (c : ℝ)
    (hc : ∀ i, bsCall σ (t i : ℝ≥0) (k i) = c) :
    (∀ s : Set.Iic T, t 0 ≤ s → ∃! x : ℝ, bsCall σ (s : ℝ≥0) x = c) ∧
    ∀ κ : Set.Iic T → ℝ, (∀ s, t 0 ≤ s → bsCall σ (s : ℝ≥0) (κ s) = c) → ∀ i, κ (t i) = k i := by
  sorry

/-- **Elementary bounds.** In every full-surface model, the expected payoff `E[(M_{t_i} - k_i)^+]` is
the Black-Scholes price `c_i`. Each `c_i` is positive, the exercise values are bounded above, and
`max c_i ≤ A ≤ c_1 + ... + c_{n+1}`. This holds for every vector `k` of real strikes. -/
theorem elementary_bounds.{u} (σ : ℝ) (hσ : 0 < σ) (n : ℕ) (T : ℝ≥0)
    (t : Fin (n + 1) → Set.Iic T) (ht : StrictMono t) (ht0 : 0 < (t 0 : ℝ≥0))
    (k : Fin (n + 1) → ℝ) (M : FullSurfaceModel.{u} σ T) :
    (∀ i, ∫ ω, max (M.price (t i) ω - k i) 0 ∂M.P = bsCall σ (t i : ℝ≥0) (k i)) ∧
    (∀ i, 0 < bsCall σ (t i : ℝ≥0) (k i)) ∧
    BddAbove {a | ∃ ν : M.Ω → Fin (n + 1),
      IsExerciseRule M.filtration t ν ∧ a = exerciseValue M.P M.price t k ν} ∧
    (∀ i, bsCall σ (t i : ℝ≥0) (k i) ≤ M.value t k) ∧
    M.value t k ≤ ∑ i, bsCall σ (t i : ℝ≥0) (k i) := by
  sorry

/-- **Dividends and admissible strikes.** The admissible vectors are exactly the vectors of effective
strikes `k_i = K - (d_i + ... + d_n)`, `k_{n+1} = K`, of a call with strike `K` on a stock with positive
dividends `d_1, ..., d_n` and `k_1 > 0`. Exercise just before the date with index `i`, when the stock is
worth `x` plus the dividends still to be paid, pays `(x - k_i)^+`. -/
theorem dividend_reduction (n : ℕ) :
    (∀ k : Fin (n + 1) → ℝ, IsAdmissible k ↔
      ∃ (K : ℝ) (d : Fin n → ℝ), (∀ j, 0 < d j) ∧ 0 < effectiveStrike K d 0 ∧
        k = effectiveStrike K d) ∧
    ∀ (K : ℝ) (d : Fin n → ℝ) (i : Fin (n + 1)) (x : ℝ),
      max (x + remainingDividends d i - K) 0 = max (x - effectiveStrike K d i) 0 := by
  sorry

end AmericanCallFullSurfaceMinimaxFactor
