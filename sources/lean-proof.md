# The proof that Lean checks

This file describes the Lean proof and compares it with the written proof in `sources/proof.md`. The
statements agree. The route agrees for the elementary bounds, the normal law, the strike curve, the
variance budget and the pricing rules. For the deep strikes it agrees except that the overlaps are
bounded under the original measure, without a change of measure. It differs for the construction of the models
(Sections 5 to 7 of the written proof) and for the exclusion of continuous paths (second half of
Section 8). Lean proves every compared theorem without a cited result as a hypothesis.

All names below are in the namespace `AmericanCallFullSurfaceMinimaxFactor`. File names are relative to
the folder of the same name.

## Why the construction is different

The written proof builds the model from a stochastic differential equation with switching, and finds its
marginal laws from a parabolic system. Mathlib has no theory of such equations or of local times. The
Lean proof keeps the idea, which is to let paths above the strike curve pay for its rise by fast
excursions, and carries it out on a lattice.

## Outline

**1. The normal law (`MillsRatio.lean`).** Let `h = φ/N` be the inverse Mills ratio and `g(s) = s + h(s)`.
Lean proves `g > 0`, `h g < 1` and `g² + hg - 1 ≥ 0`, so `h` is convex and lies above its tangent lines.
With `1 - e^{-x} ≤ x` this gives one inequality, `mills_budget`, for `w > 0` and all real `s`, `r`:

    h(s) (1 + g(s) (1 - e^{-wr})/w) N(s - max(r, 0)) ≤ φ(s - r).

**2. The strike curve (`StrictPrice.lean`, `Curve.lean`, `EqualPrice.lean`).** The price falls strictly in
the strike, so each price in `(0, 1)` has one strike. Lean works in variance time `v = σ² s`. With
`w = √v`, `d = -(log K)/w - w/2`, `h = h(d)` and `g = d + h`, put `y = K g/(w + g)` and
`Θ = h (w + g)/w²`. The implicit function theorem gives `K' = Θ (K - y)/2 > 0`. If `f(v, ·)` is the density of
the logarithm of the price at variance time `v`, step 1 becomes, for all real `u`,

    (1 - y(v) e^{-u}) Θ(v) ∫_{max(u, log K(v))}^∞ f(v, r) dr ≤ f(v, u).

**3. The lattice walk (`LatticeLaw.lean`, `LocalLimit.lean`).** A walk on the points `e^{iδ}` moves by one
place with a probability near `ϖ` and stays otherwise. Its price is a martingale and one step takes the
variance time `ϖ δ²`. The mass at `i` after `n` steps is a Fourier integral. Dominated convergence gives a
local limit theorem: the mass is `δ f(v, iδ)` with an error of at most `ζ δ`, uniformly on compact sets.
Convergence of characteristic functions gives the limit law.

**4. Excursions on the lattice (`WalkMass.lean`, `WalkChain.lean`, `WalkLaw.lean`, `Walk.lean`).** From some
points `x` above the strike the chain may start an excursion. In an excursion it moves in every step, until
it reaches `x + 1` or a lower end `ℓ`, or is stopped. The mass of the excursions from `x` stays below the
stationary profile `g(x)(1 - e^{ℓδ}/e^{iδ})`. A discrete form of the budget in step 2 then says that the
excursions at a point never carry more mass than the walk moves from there. So the chain can be arranged so
that after each step its position has exactly the law of the position of the walk after that step.

The value of the chain is measured by a potential. It is the payoff outside an excursion. In an excursion it
is linear in the price, zero at the lower end and equal to the payoff at the upper end. It is never below the
payoff. A move does not lower its mean, and the start of an excursion raises it. This gain pays for the rise
of the strike in the step, up to the number `walkError`. So randomised exercise at the steps `n₀, ..., N` is
worth at most the European price at step `N` plus the sum of these errors (`exists_walk`).

**5. The choice of the excursions (`BlockSums.lean`, `BlockBounds.lean`, `Blocks.lean`).** Variance time is cut
into short blocks. In a block that starts at `v'` the weight at the point `x` is
`(1 - 4η) ϖ δ² Θ(v') f(v', xδ)`, for `x` from the strike at the end of the block up to a high level `e^R`, and all
excursions are stopped at the end of the block. For a small slack `η`, a large `R`, short blocks, a small `ϖ`
and then a small mesh `δ`, the total error is at most any given `ε` (`exists_walkInput`).

**6. Passage to the limit (`WalkMoments.lean`, `WalkLimit.lean`, `Approx.lean`, `PathLimit.lean`).** The walk is
read at the dyadic times. For fixed `ϖ` the mesh tends to zero. The laws of the paths are tight because fourth
moments are bounded, so Prokhorov's theorem gives a cluster point. It has the Black-Scholes laws at all dyadic
times and it is the law of a martingale. Let `b > T` be a fixed whole number. Randomised exercise at finitely many
dyadic times in `[t_1, b]` is worth at most `c + ε`, and up to `b` the fourth moments of the increments are at most
`C |s - t|²`. The constant `C` depends on `ε`.

**7. The model with continuous paths (`BrownianMotion.lean`, `DyadicTimes.lean`, `RightVersion.lean`,
`RightExercise.lean`, `ContinuousModel.lean`).** Kolmogorov's argument turns the last bound into continuous
paths. The laws at other times and the martingale property follow by limits along dyadic times. A stopping time
is approximated by the dyadic numbers just after it. Fatou's lemma then gives `E (M_τ - κ(τ))^+ ≤ c + ε` for every
stopping time `τ` in `[t_1, T]`. This is `exercise_at_any_time`.

**8. The model with jumps (`RightLimits.lean`, `PayoffMartingale.lean`, `JumpModel.lean`, `Attainment.lean`).** Now
`ε = 1/(q + 1)` tends to zero, and a second use of Prokhorov's theorem gives a law with the exercise bound `c`
on `[t_1, b]`, with `b` as in step 6.
The constants `C` need not stay bounded, so continuity of the paths may be lost. Doob's upcrossing inequality gives
right limits, and these form a right-continuous model. As every European price on the curve is also `c`, the
payoffs `(M_s - κ(s))^+` at the dyadic times in `[t_1, b]` form a martingale. Here `κ` is continued to `b` as the curve
of the strikes with European price `c`. Its tails are uniformly small at the dyadic
approximations of a stopping time, so the value at every stopping time with values in `[t_1, T]` is exactly `c`. This is
`attainment_with_jumps`.

**9. No attainment with continuous paths (`NoAttainment.lean`).** Lean uses no local time. Let `A` be the event
`M_{t_1} > κ(t_1)`, which has positive probability. Take finer and finer grids on `[t_1, T]`, and let `τ_n` be the
first grid time at which `M ≤ κ`, or `T` if there is none. If every stopping time with values in `[t_1, T]` were worth `c`, then optional
stopping of `M` would give

    E [κ(τ_n) - κ(t_1)] = E [(κ(τ_n) - M_{τ_n})^+ - (κ(t_1) - M_{t_1})^+].

The right side tends to zero, because the paths are continuous. But on `A` the path stays above the curve for some
time, so `κ(τ_n) - κ(t_1)` stays above a positive random variable. This is a contradiction.

**10. Deep strikes (`DeepStrikeTails.lean`, `DeepStrikeOverlap.lean`, `DeepStrikes.lean`).** Write the common price as
`c = e^{-G²/2}` with `G ≥ 0`, and take `G` so large that every strike is at least `1`. Chernoff's bound and the normal mass of one interval show that the logarithm of the strike at date `t`,
divided by `σ√t`, is within a bounded distance of `G`. For two dates `0 < s < r` with `q = √(s/r)`, an exponential bound in
two variables gives an overlap of at most `exp(-G²/(1 + q) + D G)`. This is of smaller order than `c`, because `q < 1`.
So exercise at the first date with the price above the strike is worth at least `(n + 1 - ε) c` for large `G`.

**11. The factors (`Main.lean`).** The elementary bounds put every value between the largest and the sum of the
European prices. So the root-sum-square rule has a factor of at most `√(n + 1)`, and the spread and the
Black-Scholes rule have at most `n + 1`. Steps 7 and 10 supply, for one strike vector, models in `C` with values at most
`(1 + ε) c` and at least `(n + 1 - ε) c`. Then `ε → 0`.

## The written proof, step by step

"proved" means that the named theorem states the step, perhaps in other variables. "replaced" means that Lean
proves the result that needed the step in another way, by the named theorems.

| `sources/proof.md` | Lean | What Lean proves |
|---|---|---|
| Section 0, identity (0.1) | replaced: `hasDerivAt_priceFn_comp` | The derivative of the price along a curve, in which the density terms cancel except one. |
| Section 0, equations for `p` and `C` in time | replaced: `latticeLaw_local_limit`, `walk_tendsto_bsLaw` | The marginal laws come from the walk, not from a differential equation. |
| Section 1, (1.1) | proved: `elementary_bounds` | The bounds for every vector of real strikes and every model. |
| Lemma 1, `g > 0` and `h' = -hg < 0` | proved: `add_mills_pos`, `mills_pos`, `hasDerivAt_mills` | For all real arguments. |
| Lemma 1, `1 - hg > 0` | proved: `mills_mul_lt_one` | For all real arguments. |
| Lemma 1, `h'' > 0` | replaced: `mills_convexity` | `g² + hg - 1 ≥ 0`. The strict sign is not proved and not needed. |
| Lemma 2, `0 < y < k` | proved: fields `y_pos`, `y_lt` of `IsStrikeCurve`, from `exists_strikeCurve` | For the strike curve at every positive variance time. |
| Inequality (2.1) | replaced: `mills_tangent`, `mills_budget` | The tangent line inequality `h(s + r) ≥ h(s)(1 - g r)` for all real `r`, from which the written proof derives (2.1) for `r ≥ 0`. The proof of `mills_budget` uses it directly. The inequality (2.1) for `φ` is not stated. |
| Lemma 2, (I) and (II) | replaced: `mills_budget` | One inequality for both sides of the strike. |
| Section 3, the curve `k(t)` | proved: `equal_price_curve`, `IsStrikeCurve.eq_of_price` | Existence, uniqueness among all real strikes, and `k(t_i) = k_i`. |
| Section 3, (3.1) and `k' > 0` | proved: field `hasDerivAt`, from `exists_strikeCurve`; `IsStrikeCurve.strictMonoOn` | In variance time, `K' = Θ (K - y)/2`. |
| Section 4, (4.1) | proved: field `budget`, from `exists_strikeCurve` | In log price and without a slack factor. The slack enters in `block_walkInput`, where the weights have the factor `1 - 4η`. |
| Section 5, tents, smoothing, densities by type, (5.1) to (5.5) | replaced: `WalkInput.excursionMass_bounds`, `WalkInput.sum_excursionMass_le`, `block_walkInput` | Excursion masses on the lattice, their profile, and the budget that they obey. |
| Lemma 3 (Section 6), existence | replaced: `WalkInput.exists_chain`, `exists_approx`, `exists_limit_law`, `exists_continuous_model` | A chain, and then a continuous martingale as a limit. |
| Lemma 3, marginal laws | replaced: `IsExcursionChain.law`, `walk_tendsto_bsLaw` | After each step the position of the chain has the law of the position of the walk. If the mesh tends to zero and the variance time to `σ² s`, the law of the price of the walk tends weakly to the Black-Scholes law `mu_s`. |
| Lemma 3, square integrability | replaced: `IsLatticeWalk.integral_pow_four_le`, `IsLatticeWalk.integral_increment_pow_four_le` | Bounds for fourth moments of the walk, uniformly in the mesh `0 < δ ≤ 1`. |
| Section 6, the model | replaced: `exists_near_floor_law`, `exists_continuous_model` | A model on all of `[0, T]`, built at once and not from two pieces. |
| Section 7, test functions, (7.1), (7.2) | replaced: `WalkInput.payoff_le_potential`, `WalkInput.potential_step` | The potential of the chain and its change in one step. |
| Section 7, (7.3), (7.4) | replaced: `IsExcursionChain.integral_potential_le`, `exists_walk` | The bound for randomised exercise on the lattice. |
| Section 7, bound for `E B^-_T` | replaced: `IsExcursionChain.integral_loss_le`, `block_walkError`, `exists_walkInput` | The total error is at most `ε`. |
| Section 7, statement 4 | proved: `exercise_at_any_time` | As stated, and also that the payoff is integrable. |
| Section 7, statement 1 | proved: `full_surface_minimax`, part 1 | For `J` and for `C`. |
| Section 8, limits of models | replaced: `exists_floor_law` | The limit is taken in the laws of dyadic paths. |
| Section 8, right-continuous version | replaced: `ae_exists_rightLimit`, `exists_right_regularisation` | Right limits by Doob's upcrossing inequality. The filtration is the one generated by the version, not a completed one. |
| Section 8, attainment in `J` | proved: `attainment_with_jumps` | As stated. |
| Section 8, no such model in `C` | proved in another way: `not_all_exercise_eq`, `no_attainment_with_continuous_paths` | Step 9 above, with no use of Tanaka's formula. |
| Lemma 4, size of `b_i` | replaced: `strike_log_near` | For `G ≥ 0` and strikes of at least `1`, the normalised logarithms of the strikes are within a bounded distance of `G`. |
| Lemma 4, overlaps | replaced: `overlap_le`, `overlap_small` | An exponential bound under the original measure, without a change of measure. |
| Lemma 4, conclusion | replaced: `exists_deep_strikes` | For every `ε > 0`, some admissible vector with equal prices `c` has a Black-Scholes value of at least `(n + 1 - ε) c`. This part of the limit in `c` is all that the lower bounds need. |
| Section 9, upper bounds | proved: `rootSumSquare_factor`, `div_le_card` | The factors `√(n + 1)` and `n + 1`. |
| Section 9, lower bounds | proved: `full_surface_minimax`, parts 2 to 5 | For every European-only rule, and for the Black-Scholes rule. |
| Setting: effective strikes | proved: `dividend_reduction` | The admissible vectors are the vectors of effective strikes. |
| Numerical checks | not in Lean | They illustrate the theorem. No claim depends on them. |

## Two facts that the written proof takes for granted

- **A Brownian motion exists.** Mathlib defines Brownian motion but does not yet have an existence theorem. `exists_brownian`
  proves one with all paths continuous. The class `C` is therefore not empty, and part 5 of the main theorem is not
  about an empty set of processes.
- **Suprema.** `elementary_bounds` includes that the exercise values are bounded above. So the American value is a true
  supremum.
