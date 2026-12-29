# The best guarantee for an American call given all European prices

## Setting

Fix sigma > 0, an integer n >= 1, and dates 0 < t_1 < ... < t_n < t_{n+1} = T. Interest rates are zero.
Known cash dividends d_1, ..., d_n > 0 are paid at t_1, ..., t_n. The stock at time t is M_t plus the
dividends still to be paid, where M is a nonnegative martingale with M_0 = 1. An American call with strike K
is exercised only just before a dividend or at T, and exercise at t_i pays (M_{t_i} - k_i)^+, where
k_i = K - (d_i + ... + d_n) for i <= n and k_{n+1} = K. Assume k_1 > 0. The admissible vectors are then exactly
all k = (k_1, ..., k_{n+1}) with 0 < k_1 < ... < k_{n+1}.

Let W be a standard Brownian motion and mu_t the law of exp(sigma W_t - sigma^2 t/2).

**Models.** A *full-surface model* is a filtered probability space carrying a right-continuous martingale
M = (M_t), 0 <= t <= T, such that M_t has law mu_t for **every** t in [0,T]. J is the class of all full-surface
models. C is the subclass in which M has continuous paths.

**Values.** For a model and an admissible k,

    A = sup E[(M_tau - k_tau)^+],

the supremum being over stopping times tau of the model's filtration with values in {t_1, ..., t_{n+1}},
where k_tau = k_i on {tau = t_i}. Put c_i = E[(M_{t_i} - k_i)^+], which is the same number in every
full-surface model. A_BS(k) is the value of A when M_t = exp(sigma W_t - sigma^2 t/2) with the filtration of W.

**Pricing rules.** With sigma and the dates fixed, a *European-only rule* is any function P(k) > 0 of the
admissible vector k. For X in {J, C} let

    F_X(P) = sup max(P(k)/A, A/P(k)),

the supremum being over all admissible k and all models in X. Let P_2(k) = (c_1^2 + ... + c_{n+1}^2)^(1/2).

## Theorem

For every n >= 1, every sigma > 0, every schedule 0 < t_1 < ... < t_n < T, and for both X = J and X = C:

1. **(Floor law)** If k is admissible and c_1 = ... = c_{n+1} = c, then the infimum of A over models in X equals c.
2. **(Minimax factor)** min over P of F_X(P) = sqrt(n+1), and the minimum is attained by P_2.
3. **(Black-Scholes rule)** F_X(A_BS) = n+1.

Two further statements hold for an admissible k with c_1 = ... = c_{n+1} = c. For t in [t_1, T] let k(t) be the
unique number with E[(M_t - k(t))^+] = c in full-surface models, so that k(t_i) = k_i.

4. **(Exercise at any time)** For every eps > 0 there is a model in C with E[(M_tau - k(tau))^+] <= c + eps for
   every stopping time tau with values in [t_1, T].
5. **(Attainment with jumps)** There is a model in J in which E[(M_tau - k(tau))^+] = c for every stopping time tau
   with values in [t_1, T]; in particular A = c. No model in C has this property for all such tau.
