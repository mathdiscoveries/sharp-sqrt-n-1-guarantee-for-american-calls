# Formalization Status (`AmericanCallFullSurfaceMinimaxFactor`)

**Remaining barriers: 0 of 7 compared theorems. External hypotheses: 0.**

The library proves all 7 compared theorems. The proofs use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. There is no `sorry` outside `Challenge.lean` and no `native_decide`.

| # | Compared theorem | Status | Module |
|---|---|---|---|
| 1 | `full_surface_minimax` | proved, no external hypothesis | `Main` |
| 2 | `exercise_at_any_time` | proved, no external hypothesis | `Attainment` |
| 3 | `attainment_with_jumps` | proved, no external hypothesis | `Attainment` |
| 4 | `no_attainment_with_continuous_paths` | proved, no external hypothesis | `NoAttainment` |
| 5 | `equal_price_curve` | proved, no external hypothesis | `EqualPrice` |
| 6 | `elementary_bounds` | proved, no external hypothesis | `Elementary` |
| 7 | `dividend_reduction` | proved, no external hypothesis | `Elementary` |

`Verify.lean` prints the axioms of the declarations that it names, the compared theorems among them.

## Tools that Mathlib lacks, and what the package does

- **Stochastic differential equations with switching, and parabolic systems.** The written proof uses them to build
  the models. The Lean proof uses a lattice walk with excursions and weak limits.
- **Tanaka's formula and local time.** The written proof uses them to exclude models with continuous paths. The Lean
  proof uses optional stopping on finer and finer grids.
- **Existence of Brownian motion.** Mathlib has the definition but not yet an existence theorem. `BrownianMotion.lean`
  proves that a Brownian motion with continuous paths exists.

`sources/lean-proof.md` compares the two proofs step by step.

## Earlier work

No compared theorem has a result of these works as a hypothesis. The full list, with links, is in `README.md`.

- **Lowest prices when only some laws are fixed.** Vladimir Piterbarg (SSRN 5510958) has a lower bound for a call with
  two exercise dates, given the laws at these dates. That work and its companion (SSRN 7688081) study when one model
  attains many such bounds.
  The texts of both works were not available for the comparison. Timur Misirpashayev (arXiv:2611.38922) gives the lowest
  price for finitely many exercise dates. Only the laws at these dates are fixed there. This package fixes the laws at
  all times.
- **Low prices given all European calls.** Nelson Vadori (arXiv:2203.06865) reaches low prices of a call with two
  exercise dates by heuristic reasoning and learned volatilities, without a theorem on the infimum.
- **Martingales with given laws.** David Hobson (arXiv:1210.1391, arXiv:1505.03709), George Lowther (arXiv:0808.2319),
  Beiglböck, Lowther, Pammer and Schachermayer (arXiv:2109.12927), Brückerhoff, Huesmann and Juillet
  (arXiv:2006.10478) and the book of Hirsch, Profeta, Roynette and Yor construct such martingales. Jourdain and Zhou
  (arXiv:1607.00077) prove that calibrated models with a switching volatility factor exist. This package constructs
  its own models and uses none of these.
- **The largest European price as an estimate.** Tyler B. Hughes, "The sharp worst-case ratio of an American call to Black's approximation over any number of dividends", compares the American price with the largest European price when
  no option price is fixed. Fix a schedule of n ≥ 1 positive dividends with total Δ, initial stock price S and strike K satisfying 0 < Δ < S ≤ K. The least upper bound of the American price divided by the largest European price is n+1 over nonnegative martingale models in which the largest European price is positive.
- **Normal hazard function.** Gasull and Utzet (arXiv:1307.3433) credit Sampford and Shenton independently for strict convexity of the reciprocal Mills ratio on the nonnegative half-line. The package proves the convexity it needs.
- **Brownian motion in Lean.** Degenne, Ledvinka, Marion and Pfaffelhuber (arXiv:2511.20118) constructed it before.
  `BrownianMotion.lean` is a separate proof and shares no code with theirs.

## Not part of the statements

- Whether a model with continuous paths has the American value `c` at the `n + 1` exercise dates alone is open here.
  `no_attainment_with_continuous_paths` is about all stopping times with values in `[t_1, T]`.
- The factors are worst cases over all admissible strike vectors, `0 < k_1 < ... < k_{n+1}`. `elementary_bounds` holds
  for each strike vector, but the sharpness of the factors is about the supremum over these vectors, not about a single contract.
- The numerical checks in the written proof illustrate the theorem and are not formalized.
