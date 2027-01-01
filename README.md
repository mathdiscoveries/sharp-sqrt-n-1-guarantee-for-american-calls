# Sharp sqrt(n+1) guarantee for American calls (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

An American call on a stock with `n ≥ 1` known positive cash dividends, paid at dates `0 < t_1 < ... < t_n` before
the maturity `T = t_{n+1}`, can be exercised just before a dividend or at maturity. Suppose that every European
option price on the stock net of the dividends still to be paid, for all strikes and all maturities, agrees with
Black-Scholes for a volatility `σ > 0`. How much
does this say about the American price? This package proves that it fixes the price only up to a factor. Over all
admissible strike vectors `0 < k_1 < ... < k_{n+1}`, two models with these European prices can give American prices
whose ratio is arbitrarily close to `n + 1`, even if the stock price jumps only by the dividends. The best
worst-case factor for a rule based on European prices is `√(n + 1)`. The root-sum-square of the `n + 1` European prices attains it.

The setting has zero interest rate, constant positive volatility, and a stock equal to a positive right-continuous
martingale, in the filtration used for exercise, plus the dividends still to be paid. The factors are worst
cases over all admissible strike vectors. They are approached
for strikes that tend to infinity and say nothing exact about a given contract.

## Scope and Verified Claims

`Challenge.lean` states 7 theorems. The library proves all of them, `Solution.lean` exports the proofs and
`comparator.json` lists them. There is no `sorry` outside `Challenge.lean`, no `native_decide` and no external
hypothesis. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The names are in the namespace `AmericanCallFullSurfaceMinimaxFactor`. Models are filtered probability spaces with a
right-continuous martingale on `[0, T]` whose law at **every** time is that of Black and Scholes. The class
`J` has all of them and the class `C` those with continuous paths.

In items 1 to 6 the volatility `σ` is positive, `n ≥ 1`, and the dates satisfy `0 < t_1 < ... < t_{n+1} = T`. A strike
vector `k` is admissible if `0 < k_1 < ... < k_{n+1}`. Items 2 to 5 are about an admissible `k` whose `n + 1` European
prices are all equal to `c`.

1. `full_surface_minimax`. For both classes, with all worst cases and suprema taken over the admissible `k`:
   - if `k` is admissible and its `n + 1` European prices are all equal to `c`, the infimum of the American value is `c`;
   - the least worst-case factor of a European-only rule is `√(n + 1)`, and the root-sum-square attains it;
   - the supremum of the ratio of two American values of the same call is `n + 1`;
   - the Black-Scholes American price has the worst-case factor `n + 1`.
2. `exercise_at_any_time`. For every `ε > 0` there is a model with continuous paths in which every stopping time with
   values in `[t_1, T]` is worth at most `c + ε` against the curve of strikes with European price `c`.
3. `attainment_with_jumps`. There is a model in which every such stopping time is worth exactly `c`
   against this curve. Its American value for `k` is `c`.
4. `no_attainment_with_continuous_paths`. No model with almost surely continuous paths gives every such
   stopping time the value `c` against this curve.
5. `equal_price_curve`. At each time in `[t_1, T]` exactly one real strike has the European price `c`, and the curve of
   these strikes passes through the strikes `k_i` at the dates `t_i`.
6. `elementary_bounds`. For every vector of real strikes and every model, the `n + 1` European prices are positive
   and the American value lies between the largest of them and their sum. Each exercise value is the expected
   payoff of a rule and is at most that sum. A realized payoff can be arbitrarily large.
7. `dividend_reduction`. The strike vectors `0 < k_1 < ... < k_{n+1}` are exactly the effective strikes of a call on a
   stock with positive cash dividends and a positive first effective strike.

## The proof

`sources/proof.md` is the written proof and `sources/lean-proof.md` describes the Lean proof, with a table that
compares them. Both let the paths above the strike curve pay for its rise by fast excursions, and an inequality for
the inverse Mills ratio of the normal law shows that the diffusion supplies enough movement for them. The Lean
proof builds the models from a random walk on a geometric lattice and passes to the limit with Prokhorov's theorem.
The package also contains a construction of Brownian motion with continuous paths.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements, the proofs under the same names, and the
  list of compared theorems.
- `AmericanCallFullSurfaceMinimaxFactor/Defs.lean`: the definitions of `Challenge.lean`.
- `BrownianMotion.lean`, `Surface.lean`, `BlackScholes.lean`, `Elementary.lean`: Brownian motion, the European
  prices, the Black-Scholes model and the elementary bounds.
- `Construction.lean`: the strike curve, the lattice walk and the laws of paths, as definitions.
- `StrictPrice.lean`, `MillsRatio.lean`, `Curve.lean`, `EqualPrice.lean`: the strike curve and its budget.
- `LatticeLaw.lean`, `LocalLimit.lean`: the lattice walk and its limit theorems.
- `WalkMass.lean`, `WalkChain.lean`, `WalkLaw.lean`, `Walk.lean`: the walk with excursions.
- `BlockSums.lean`, `BlockBounds.lean`, `Blocks.lean`: the choice of the excursions.
- `WalkMoments.lean`, `WalkLimit.lean`, `Approx.lean`, `PathLimit.lean`: the limit of the walks.
- `DyadicTimes.lean`, `RightVersion.lean`, `RightExercise.lean`, `ContinuousModel.lean`: the model with continuous
  paths.
- `RightLimits.lean`, `PayoffMartingale.lean`, `JumpModel.lean`: the model with jumps.
- `Attainment.lean`, `NoAttainment.lean`: exercise at any time.
- `DeepStrikeTails.lean`, `DeepStrikeOverlap.lean`, `DeepStrikes.lean`: the Black-Scholes value for deep strikes.
- `Main.lean`: the main theorem.
- `Examples.lean`, `Sanity.lean`: a choice of data for the hypotheses of each compared theorem, and tests of the
  definitions.
- `Verify.lean`: prints the axioms of the declarations that it names, the compared theorems among them.

## Prior Work and Antecedents

The dated searches in `sources/litsearch.md` record the queries, results and limits of the literature comparison,
with the internal run-assignment line and metadata columns omitted while all queries, dates, results and source
qualifications are preserved.
We found no earlier work with the factors above when the whole surface is fixed. The nearest works are these.

- Timur Misirpashayev, *[Constructive Model-Free Lower Bound for Bermudan Options](https://arxiv.org/abs/2611.38922)*. Lower bounds when only the laws at the exercise dates are fixed and exercise depends only on the prices at these dates. Restricting a full-surface model to the exercise dates gives a martingale coupling of these laws, and every rule that uses only these prices is an exercise rule of the model. So the lower bound there is at most the one here. Attainment in the finite-date problem alone does not establish attainment for the full surface.
- Vladimir Piterbarg, *[Robust Lower Bound for a Canary Call](https://ssrn.com/abstract=5510958)*. SSRN 5510958. A lower bound from the laws at two dates. The text of the paper was not available for the comparison.
- Vladimir Piterbarg, *[Universal Minimal Measures for Canary Options: Explicit Families and Exact Thresholds](https://ssrn.com/abstract=7688081)*. SSRN 7688081. A companion to SSRN 5510958 on when one martingale measure attains the lower bounds of many two-date options at once. The text of the paper was not available for the comparison.
- Nelson Vadori, *[Calibration of Derivative Pricing Models: a Multi-Agent Reinforcement Learning Perspective](https://arxiv.org/abs/2203.06865)*. Studies low Bermudan prices under calibration to all European calls by heuristic reasoning and learned volatilities, without a theorem on the infimum.
- David Hobson, Anthony Neuberger, *[Model uncertainty and the pricing of American options](https://doi.org/10.1007/s00780-016-0314-2)*; preprint *[On the value of being American](https://arxiv.org/abs/1604.02269)*. The highest price of an American option given European prices.
- Anthony Neuberger, *Bounds on the American option*. Working paper, University of Warwick, 2007. An earlier version of the work of Hobson and Neuberger on upper bounds.
- David Hobson, Dominykas Norgilas, *[Robust bounds for the American put](https://doi.org/10.1007/s00780-019-00385-4)*. Zbl 1411.91558. The highest price of an American put given European prices.
- David Hobson, Dominykas Norgilas, *[Model-independent upper bounds for the prices of Bermudan options with convex payoffs](https://arxiv.org/abs/2503.13328)*. Upper bounds from the laws at two dates.
- Sven Karbach, *[Sharp upper bounds for Bermudan puts from European option smiles](https://arxiv.org/abs/2612.26498)*. The highest price of a Bermudan put given the European prices at its exercise dates.
- Tongseok Lim, *[Optimal exercise decision of American options under model uncertainty](https://arxiv.org/abs/2310.14473)*. An upper bound for options with two exercise dates.
- Yongqing Xu, *[Robust bounds for American fixed-strike lookback puts](https://arxiv.org/abs/2611.30980)*. The highest price of a lookback put given finitely many laws.
- Ivan Guo, Jan Obłój, *[Robust Pricing and Hedging of American Options in Continuous Time](https://arxiv.org/abs/2510.05463)*. Duality between superhedging and the highest model price.
- David G. Hobson, *[Fake Exponential Brownian Motion](https://arxiv.org/abs/1210.1391)*. Continuous martingales other than geometric Brownian motion with the same laws at all times. No exercise value is studied.
- Mathias Beiglböck, George Lowther, Gudmund Pammer, Walter Schachermayer, *[Faking Brownian motion with continuous Markov martingales](https://arxiv.org/abs/2109.12927)*. A continuous Markov martingale with Brownian laws at all times that is not strongly Markov.
- David Hobson, *[Mimicking martingales](https://arxiv.org/abs/1505.03709)*. Pure-jump martingales with given laws at all times.
- George Lowther, *[Fitting Martingales To Given Marginals](https://arxiv.org/abs/0808.2319)*. A unique fit of given laws by a martingale in a class of strong Markov processes.
- Martin Brückerhoff, Martin Huesmann, Nicolas Juillet, *[Shadow martingales - a stochastic mass transport approach to the peacock problem](https://arxiv.org/abs/2006.10478)*. Martingales with prescribed marginals for which the evolutions of specified initial submeasures are minimal in convex order.
- Alfred Müller, Ludger Rüschendorf, *[On the optimal stopping values induced by general dependence structures](https://doi.org/10.1239/jap/1005091031)*. Zbl 1002.60033. Extreme values of optimal stopping over all joint laws with given marginals, without a common martingale. Compared from its abstract.
- Sebastian Herrmann, Florian Stebegg, *[Robust Pricing and Hedging around the Globe](https://arxiv.org/abs/1707.08545)*. Superhedging duality for payoffs that include American options when the first and last laws are given. Compared from its abstract.
- Z. Liu, *[Backward Monge martingales and the value of history: exact calibration, dynamic decisions and sharp exercise bounds](https://doi.org/10.5281/zenodo.25233825)*. How much the highest price can fall when the models must be Markov. Compared from its abstract.
- Alexander M. G. Cox, Christoph Hoeggerl, *[Model-independent no-arbitrage conditions on American put options](https://arxiv.org/abs/1301.5467)*. The elementary lower bound for an American put is attained when one maturity is given.
- Erhan Bayraktar, Yu-Jui Huang, Zhou Zhou, *[On hedging American options under model uncertainty](https://arxiv.org/abs/1309.2982)*. Lower and upper hedging prices with finitely many traded options. Also published as doi:10.1137/140961869.
- Benjamin Jourdain, Alexandre Zhou, *[Existence of a calibrated regime switching local volatility model](https://arxiv.org/abs/1607.00077)*. Calibrated models whose volatility switches at rates that depend on the price. No exercise value is studied. Also published as doi:10.1111/mafi.12231.
- Francis Hirsch, Christophe Profeta, Bernard Roynette, Marc Yor, *[Peacocks and associated martingales, with explicit constructions](https://doi.org/10.1007/978-88-470-1908-9)*. A book on martingales with given laws. Named as background. The text was not opened.
- Fischer Black, Myron Scholes, *[The pricing of options and corporate liabilities](https://doi.org/10.1086/260062)*. This package's Lemma 4, in the written proof, uses the Black-Scholes European call formula at unit spot and zero interest. For positive volatility, maturity and strike, `bsCall_eq_priceFn` derives this special case by Gaussian integration for use in `exists_strikeCurve`. The paper was identified from its bibliographic record.
- Fischer Black, *[Fact and fantasy in the use of options](https://doi.org/10.2469/faj.v31.n4.36)*. Origin of the rule that prices an American call by the larger of European prices. As Kevin W. Lu describes it for one dividend, the rule subtracts from the spot only the dividends before each expiry. The maximum used here takes all prices in the reduced model, with spot 1 and the reduced strikes, so the prices at the earlier dates can differ. Named from its bibliographic record.
- Kevin W. Lu, *[Discrete dividends after maturity adjust the stock and strike prices](https://arxiv.org/abs/2607.24973)*. Describes Black's rule for one dividend. The spot in each European price is reduced by the dividends before its expiry only.
- Tyler B. Hughes, *[The sharp worst-case ratio of an American call to Black's approximation over any number of dividends](https://github.com/mathdiscoveries/black-approximation-any-number-dividends)*. Fix a schedule of n ≥ 1 positive dividends with total Δ, initial stock price S and strike K satisfying 0 < Δ < S ≤ K. The least upper bound of the American price divided by the largest European price is n+1 over nonnegative martingale models in which the largest European price is positive. No option price is fixed there, so it does not give the factors above.
- Armengol Gasull and Frederic Utzet, *[Approximating Mills ratio](https://arxiv.org/abs/1307.3433)*. Their introduction credits Sampford and Shenton independently for strict convexity of the reciprocal Mills ratio on the nonnegative half-line.
- M. R. Sampford, *[Some inequalities on Mill's ratio and related functions](https://doi.org/10.1214/aoms/1177729093)*. Convexity of the hazard function of the normal law. The package has its own proof. Named from its bibliographic record.
- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *[Linear and quasi-linear equations of parabolic type](https://doi.org/10.1090/mmono/023)*. The written proof in sources/proof.md uses classical solutions of a backward parabolic system with zero boundary data to establish the marginal laws of the switching process. Lean does not state this result. It builds the models of `exercise_at_any_time` by another argument, with lattice walks and weak limits. Named from its bibliographic record.

A Lean construction of Brownian motion was given before by Rémy Degenne, David Ledvinka, Etienne Marion and Peter
Pfaffelhuber ([Formalization of Brownian motion in Lean](https://arxiv.org/abs/2511.20118)). This package has its own
proof and shares no code with it.

Correction to `sources/litsearch.md`, the entry "Specialization check" under "Outcomes of the restatement searches" and row C1 (Misirpashayev, arXiv:2611.38922). The search conclusions are preserved as originally recorded. Both entries say that the finite-date problem minimizes over a class that contains the full-surface models. This leaves out that its exercise rules see only the prices at the exercise dates, while a full-surface model may carry more information. The comparison itself holds: the prices of a full-surface model at the exercise dates form a martingale coupling of the given laws, every rule based on these prices is an exercise rule of the model, and so the lower bound for finitely many dates is at most the value of every full-surface model.

Correction to `sources/litsearch.md`, the paragraph "Original." under "Restatements". It describes class J as "cadlag". In this package class J (`classJ` in `Challenge.lean`) asks only that every path is right-continuous (`FullSurfaceModel.rightCts`). Left limits are not assumed, and the package does not prove them for the models that it constructs.

## Verification

```sh
lake build
lake env lean AmericanCallFullSurfaceMinimaxFactor/Verify.lean
```

Companion archive page:
https://mathdiscoveries.org/results/sharp-sqrt-n-1-guarantee-for-american-calls

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
