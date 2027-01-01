# Proof

> This package omits the external script described here.

Notation and the theorem are as in `target.md`. The order is: elementary bounds (1), two facts about the normal
law (2), the equal-price strike curve (3), a variance budget (4), a construction of continuous models (5-7), which
gives statements 1 and 4 for both classes since C is contained in J, then statement 5 (8) and statements 2, 3 (9).

**Idea.** To make waiting worthless, a path above the strike curve k(t) should occasionally fall to a level
y(t) < k(t), and paths below the curve should not rise above it. A fall can be made by a fast continuous excursion.
An excursion uses variance at each level it crosses, and the Black-Scholes surface fixes the total variance available
at each level and time. Lemma 2 says that the budget is sufficient, for one explicit y(t), at all levels and times.

## 0. Notation

phi and N are the standard normal density and distribution function. For t > 0 and x > 0 put w = sigma sqrt(t),

    d2(t,x) = (-log x - w^2/2)/w,   d1 = d2 + w,   D(t,x) = P(M_t > x) = N(d2(t,x)),

p(t,x) = phi(d2)/(xw), the density of mu_t, and C(t,x) = E[(M_t - x)^+]. Since d1^2 - d2^2 = -2 log x,
phi(d1) = x phi(d2), so

    x^2 p(t,x) = phi(d1(t,x))/w.                                                        (0.1)

Also d_t p = (sigma^2/2)(x^2 p)'' and d_t C = (sigma^2/2) x^2 p, where ' is the derivative in the space variable.
All these functions are smooth on (0,infinity)^2.

## 1. Elementary bounds

Taking tau = t_i gives A >= c_i. Since (M_tau - k_tau)^+ <= sum_i (M_{t_i} - k_i)^+, A <= c_1 + ... + c_{n+1}. So

    max c_i <= A <= c_1 + ... + c_{n+1}   in every full-surface model.                  (1.1)

## 2. Two facts about the normal law

Let h(s) = phi(s)/N(s) and g(s) = s + h(s).

**Lemma 1.** g > 0, h' = -hg < 0, and h'' > 0 on R.

*Proof.* h' = -s h - h^2 = -hg. If Z is standard normal, then E[Z | Z <= s] = -h and Var(Z | Z <= s) = 1 - sh - h^2 =
1 - hg. Hence g = s - E[Z | Z <= s] > 0 and g' = 1 - hg > 0. Next h'' = -h'g - hg' = hQ with Q = g^2 + hg - 1, and
g'' = h''. Moreover

    Q' = 2g(1 - hg) - hg^2 + h(1 - hg) = (2g + h)(1 - hg) - hg^2.

At a zero of Q we have 1 - hg = g^2, so Q' = 2g^3 > 0 there. So Q can only cross zero upwards, and if Q(s_0) <= 0 for
some s_0, then Q < 0 on (-infinity, s_0). Then g'' = hQ < 0 there, so g is concave and strictly increasing on
(-infinity, s_0) and tends to -infinity as s -> -infinity. This contradicts g > 0. So Q > 0 everywhere. []

**Lemma 2.** Fix t > 0 and k > 0. Let w = sigma sqrt(t), s = d2(t,k), g = g(s) and y = kg/(w + g). Then 0 < y < k and

    (I)   (x-y)/(k-y) <= x^2 p(t,x) / (k^2 p(t,k))                        for y < x <= k,
    (II)  (x-y)/(k-y) * D(t,x)/D(t,k) <= x^2 p(t,x) / (k^2 p(t,k))        for x >= k.

*Proof.* 0 < y < k because g > 0. Note k - y = kw/(w+g), so 1/(k-y) = (1 + g/w)/k.

(I) First, for r >= 0,

    phi(s+r) >= phi(s)(1 - g r).                                                        (2.1)

Indeed h is convex with h'(s) = -h(s)g, so h(s+r) >= h(s)(1 - gr); as N is increasing and h > 0,
phi(s+r) = h(s+r)N(s+r) >= h(s+r)N(s) >= h(s)N(s)(1 - gr).
Write x = k e^{-wr} with r >= 0. Then d1(t,x) = s + w + r, and by (0.1) the right side of (I) is
exp(-(s+w)r - r^2/2). The left side is ((w+g)e^{-wr} - g)/w. Multiplying by w e^{wr} > 0, (I) becomes

    w - g(e^{wr} - 1) <= w e^{-sr - r^2/2} = w phi(s+r)/phi(s).

Since e^{wr} - 1 >= wr, the left side is at most w(1 - gr), and (2.1) finishes the proof.

(II) By (0.1), x^2 p/D = x phi(d2)/(w N(d2)) = G(x)/w with G(x) = x h(d2(t,x)). As d2 has x-derivative -1/(xw),

    G' = h - h'/w,   G'' = (h''/w - h')/(xw) > 0        (h and its derivatives at d2(t,x)),

by Lemma 1. So G is convex. Also G'(k)/G(k) = (1 + g/w)/k = 1/(k-y). So for all x,
G(x) >= G(k)(1 + (x-k)/(k-y)) = G(k)(x-y)/(k-y), which is (II) after division by G(k). []

## 3. The equal-price strike curve

From here until the end of Section 8, k is admissible with c_1 = ... = c_{n+1} = c, and I = [t_1, T]. For t > 0,
C(t,.) decreases strictly and continuously from 1 to 0 on (0,infinity), so k(t) with C(t,k(t)) = c is well defined for
t in I, and k(t_i) = k_i. It is smooth by the implicit function theorem. Differentiating C(t,k(t)) = c,

    k'(t) D(t,k(t)) = (sigma^2/2) k(t)^2 p(t,k(t)) > 0.                                  (3.1)

Let y(t) be the number y of Lemma 2 for k = k(t). It is smooth, and kappa := min_I (k - y) > 0, y_* := min_I y > 0.
Write k for k(t), and so on, when t is clear. We have k_1 <= k <= k_{n+1} on I. Put Y_t = (M_t - k(t))^+; then
E Y_t = c for all t in I in every full-surface model.

## 4. The variance budget

Let eta in (0,1/2) and lam(t) = (1 - eta) k'(t)/(k(t) - y(t)). Then for all t in I and z > 0

    2 lam (z-y)^+ D(t, max(z,k)) <= (1 - eta) sigma^2 z^2 p(t,z).                        (4.1)

For z <= y this is trivial. For y < z <= k, (3.1) shows that the left side is
(1-eta) sigma^2 k^2 p(t,k) (z-y)/(k-y), and (I) applies. For z > k it is
(1-eta) sigma^2 k^2 p(t,k) [(z-y)/(k-y)] D(t,z)/D(t,k), and (II) applies.

## 5. Densities by type

We build a process (M, type) with types in {0} u J_0, where J_0 is a finite set of positive integers, defined next. Type 0
is the ordinary state. The types j in J_0 are fast excursions. As labels of types in Sections 5-7, j runs over J_0, also in
sum_j, while i and l run over all types, that is over {0} u J_0.

**Parameters.** They are chosen in the order eta, R, Delta, eps, V, each depending on the earlier ones. Take
R > k_{n+1} + 1 and 0 < Delta <= min(1/3, k_1/2). Let chi in C_c^infinity((0,2)), chi >= 0, with sum_{j in Z} chi(. - j) = 1, and
chi_j(x) = chi(x/Delta - j), supported inside (j Delta, (j+2) Delta). Put X_j = (j+3) Delta. Let J_0 be the finite set of
integers j with (j Delta, (j+2) Delta) meeting [k_1, R], and let m = |J_0|. Every j in J_0 satisfies
(j+2) Delta > k_1 >= 2 Delta, hence j >= 1. So the label 0 of the ordinary state is not in J_0, and each excursion type has its
grid index j as its label. Then sum_{J_0} chi_j = 1 on [k_1, R], the sum is
at most 1 everywhere, and X_j <= R + 1.

**Tents.** For k(t) < x in supp chi_j (so that y < x <= X_j - Delta) let

    Gam_j(z,x) = (min(z,x) - y)^+ (X_j - max(z,x))^+ / (X_j - x)
               = (z-y)^+ - [(X_j-y)/(X_j-x)] (z-x)^+ + [(x-y)/(X_j-x)] (z-X_j)^+,

    That_j(t,z) = 2 lam(t) * integral_{k(t)}^infinity chi_j(x) p(t,x) Gam_j(z,x) dx >= 0,

where the integrand is read as 0 for x outside supp chi_j.

The second form of Gam_j gives, as measures in z,

    -(1/2) That_j'' = s_j(t,x) dx - beta_j delta_{y(t)} - alpha_j delta_{X_j},           (5.1)
    s_j(t,x) = lam chi_j(x) p(t,x) (X_j - y)/(X_j - x) 1{x > k(t)} on supp chi_j, and 0 elsewhere,

with nonnegative bounded beta_j(t), alpha_j(t), which vanish, together with That_j and s_j, when X_j <= k(t). On supp chi_j we
have X_j - x >= Delta > 0, so the quotient is defined and bounded there. The point x = X_j lies outside supp chi_j, so
s_j(t,X_j) = 0. In words:
(5.1) is the balance of the unsmoothed tent at a fixed time t. If excursions start at the levels x with density s_j(t,x) and end when
they reach y(t) or X_j, then That_j(t,.) is the variance they use per unit of time at each level, and beta_j and alpha_j are the
rates at which they end at y(t) and at X_j. This is only a picture that motivates the choice of That_j. The process of Section 6 is
built from a smoothed tent and one more small term, and it follows the picture only approximately. The remark at the end of this
section says where its excursions start and end.

**Total variance used.** If z <= x then Gam_j(z,x) <= (z-y)^+. If z > x then Gam_j(z,x) <= z - y, and it is nonzero only
if z < X_j, which with x > j Delta gives x > z - 3 Delta. Let pbar = max of p over I x (0,infinity), which is finite. Then

    sum_j That_j(t,z) <= 2 lam (z-y)^+ [ D(t,max(z,k)) + 3 Delta pbar ].

The left side vanishes for z outside [y_*, R+1]. Let K = [y_*/2, R+2] and let m_K > 0 be the minimum of
sigma^2 z^2 p(t,z) over I x K. By (4.1), for Delta small (depending on eta, R),

    sum_j That_j <= ((1-eta) sigma^2 z^2 p + eta m_K/4) 1{y_* <= z <= R+1}.

**Smoothing.** Let rho_eps be a smooth even probability density supported in (-eps,eps), with eps < min(y_*/2, 1), and let
T_j = rho_eps * That_j (convolution in z). Since z^2 p is uniformly continuous on I x K, for eps small

    sum_j T_j <= (1 - eta/2) sigma^2 z^2 p  on I x (0,infinity),   T_j = 0 off K.          (5.2)

T_j is C^infinity on I x (0,infinity): it is 2 lam times the integral over x > k(t) of chi_j p Gam_j^eps, and Gam_j^eps is
obtained from the second form of Gam_j by replacing (.)^+ with the smooth function rho_eps * (.)^+, so it is smooth in
(t,z,x) for x in supp chi_j. By (5.1),

    -(1/2) T_j'' = rho_eps * s_j - beta_j rho_eps(. - y) - alpha_j rho_eps(. - X_j).      (5.3)

**Densities.** Let theta = eta sigma^2/(4m), V >= 2 sigma^2, and

    e_j = V^{-1}( z^{-2} T_j + theta p )  (j in J_0),      e_0 = p - sum_j e_j,
    a_j = V z^2,                                          a_0 = (sigma^2 z^2 p - sum_j a_j e_j)/e_0.

Then e_j > 0. By (5.2), sum_j e_j <= sigma^2 p/V <= p/2, so e_0 >= p/2. Since a_j e_j = T_j + theta z^2 p, (5.2) gives
a_0 e_0 >= (eta/4) sigma^2 z^2 p. Hence

    (eta/4) sigma^2 z^2 <= a_0 <= 2 sigma^2 z^2,    integral of sum_j e_j dz <= sigma^2/V.    (5.4)

Define S_j = d_t e_j - (1/2)(a_j e_j)''. By definition, and because sum_i a_i e_i = sigma^2 z^2 p and
d_t p = (1/2)(sigma^2 z^2 p)'',

    d_t e_j = (1/2)(a_j e_j)'' + S_j (j in J_0),    d_t e_0 = (1/2)(a_0 e_0)'' - sum_j S_j.     (5.5)

Let S^+, S^- be the positive and negative parts of S. The switching rates are

    r_{0j} = S_j^+/e_0,    r_{j0} = S_j^-/e_j,    all others 0.

All a_i are smooth, positive and at most C_V z^2, with C_V = max(V, 2 sigma^2). All rates are continuous, locally bounded and
locally Lipschitz on I x (0,infinity).

**Remark (where the excursions start and end).** By Lemma 3 below, at time t the switches 0 -> j occur at levels in dz with intensity
e_0 r_{0j} dz = S_j^+ dz, and the switches j -> 0 with intensity e_j r_{j0} dz = S_j^- dz. By (5.3),

    S_j = rho_eps * s_j - beta_j rho_eps(. - y) - alpha_j rho_eps(. - X_j) - (theta/2)(z^2 p)'' + d_t e_j.

So the returns have a density in z. No positive mass of them sits on the graphs of y(t) and X_j: the two sinks of (5.1) are spread over
the eps-neighbourhoods of these graphs. The last two terms add starts and returns at other levels. For example, on open sets
of (t,z) where T_j = 0 we have e_j = theta p/V, hence

    S_j = -theta (1/sigma^2 - 1/V) d_t p,   d_t log p = ( (log z)^2/w^2 - 1 - w^2/4 )/(2t).

There excursions of type j end at the rate r_{j0} = (V/sigma^2 - 1)(d_t log p)^+, in particular at all large z, and some start where
d_t p < 0. So the starts need not have the density s_j. The proof does not use the picture after (5.1). It uses the rates
S_j^+/e_0 and S_j^-/e_j as defined, and Section 7 bounds the effect of all the terms in S_j other than s_j.

## 6. The process

**Lemma 3.** There is a process (X_t, th_t), t in I, with X continuous and positive and th_t in {0} u J_0, such that:
P(X_t in dz, th_t = i) = e_i(t,z) dz for all t in I; dX = sqrt(a_th(t,X)) dB; and th jumps from i to l at rate
r_{il}(t,X_t). X is a square-integrable martingale and E[sup_I X] < infinity.

*Proof.* *Existence.* Start with law e_i(t_1,z)dz. Between jumps of th solve the SDE, whose coefficient is locally
Lipschitz in z; generate jumps of th by independent exponential clocks. This defines the process up to
zeta = lim tau_q, where tau_q is the exit time of X from (1/q, q); the jumps of th do not accumulate before tau_q because
the rates are bounded on I x [1/q,q]. Applying Ito's formula to X^2 + 1/X, whose drift is a_th + a_th/X^3 <= C_V(X^2 + 1/X),
gives E[(X^2 + 1/X)_{t ^ tau_q}] <= e^{C_V (T - t_1)} E[X^2 + 1/X]_{t_1} < infinity uniformly in q. So zeta > T almost surely.
The same bound and Doob's inequality give square integrability, the martingale property and E sup X < infinity.

*Marginals.* Let t in (t_1,T], 0 <= f_i in C_c^infinity((0,infinity)), and let q be so large that every supp f_i lies in
(1/q,q). The weakly coupled backward system

    d_s u_i + (1/2) a_i u_i'' + sum_l r_{il}(u_l - u_i) = 0 on [t_1,t] x (1/q,q),  u_i = 0 at z = 1/q, q,  u_i(t,.) = f_i

is uniformly parabolic with Hoelder coefficients and compatible data, so it has a solution that is C^{1,2} up to the boundary
(standard linear theory). For s in [t_1,t], z in (1/q,q) and a type i let P_{s,z,i} be the law of the process built as above but
started at time s from X_s = z, th_s = i, and let tau_q^s be its first exit time from (1/q,q) after time s. So exits are counted on
[s,t] only. Ito's formula, applied to u_{th_r}(r,X_r) from r = s to r = min(t, tau_q^s), gives

    u_i(s,z) = E_{s,z,i}[f_th(X_t); tau_q^s > t] >= 0,

because the drift vanishes by the backward system, u, u' and the rates are bounded on [t_1,t] x [1/q,q], u = 0 at the exit, and
u_i(t,.) = f_i; at s = t the formula reads u_i(t,z) = f_i(z). For s = t_1 the law P_{t_1,z,i} is the law of (X,th) given
X_{t_1} = z, th_{t_1} = i, and tau_q^{t_1} = tau_q. If X_{t_1} is not in (1/q,q), then tau_q = t_1 and the event {tau_q > t} is empty. So
sum_i int u_i(t_1,z) e_i(t_1,z) dz over (1/q,q) equals E[f_th(X_t); tau_q > t]. In
d/ds sum_i integral u_i e_i dz over (1/q,q) the switching terms cancel, since both the system for e and the system for u
contribute sum_j S_j(u_j - u_0), with opposite signs. Integrating the rest by parts and using u_i = 0 at the ends,

    d/ds sum_i int u_i e_i dz = (1/2) sum_i [ u_i'(1/q) (a_i e_i)(1/q) - u_i'(q) (a_i e_i)(q) ] >= 0,

because u_i >= 0 vanishes at both ends. Hence

    sum_i int f_i e_i(t,z) dz >= sum_i int u_i(t_1,z) e_i(t_1,z) dz = E[f_th(X_t); tau_q > t].

Let q -> infinity: the measure (e_i(t,z)dz)_i dominates the law of (X_t, th_t). Both have total mass 1, so they are equal. []

**The model.** On [0,t_1] let M_t = exp(sigma W_t - sigma^2 t/2). At t_1 draw th_{t_1} = i with probability
e_i(t_1,M_{t_1})/p(t_1,M_{t_1}), using independent randomness, and continue on I with the process of Lemma 3, driven by
noise independent of the past. The filtration is generated by all of this. Then M is a continuous martingale with M_0 = 1, and by
Lemma 3 and sum_i e_i = p, M_t has law mu_t for every t in [0,T]. So this is a model in C.

## 7. The value of the model; proof of statements 1 and 4

**Test function.** For X_j > k(t) let U_j(t,.) equal (z - k)^+ outside [y, X_j] and be linear on [y, X_j]. For X_j <= k(t)
let U_j = (z - k)^+. Let U_0 = (z-k)^+ and H_j = U_j - U_0. When X_j > k, with m_j = (X_j - k)/(X_j - y) in (0,1),

    U_j = m_j (z - y)^+ + (1 - m_j)(z - X_j)^+,                                          (7.1)

so U_j is convex in z. H_j is a tent supported on [y,X_j] with slopes m_j and m_j - 1. So H_j is 1-Lipschitz in z,
vanishes at y and X_j, and satisfies 0 <= H_j <= k - y <= k_{n+1}. For k < x < X_j, H_j(t,x) = (k-y)(X_j-x)/(X_j-y), so

    s_j H_j = lam (k-y) chi_j p = (1-eta) k' chi_j p   for x > k.                         (7.2)

Indeed, a point x > k in supp chi_j satisfies k < x < X_j, so the formula for H_j applies. At every other x > k, in particular at
x = X_j, both s_j and chi_j are 0, and (7.2) reads 0 = 0. If X_j <= k, then no x > k lies in supp chi_j.

As k, y are smooth, k - y >= kappa, and m_j -> 0 as k -> X_j, the U_j are Lipschitz in t, uniformly in z, with a constant C_1
depending on R, Delta.

**Decomposition.** Let U_t = U_{th_t}(t, M_t) for t in I. Then U_t >= Y_t. Between jumps of th we apply the Ito-Tanaka formula
to (7.1) (or to (z-k)^+). The local time terms are nonnegative, since the coefficients in (7.1) are. The times at which M sits at
a kink have Lebesgue measure zero, as M_t has a density. Compensating the jumps of th, we get

    U_t = U_{t_1} + (local martingale) + B^+_t - B^-_t,

with B^+, B^- nondecreasing, starting at 0, and dB^- = b_t dt. The drift on {th = 0, M <= k} is sum_j r_{0j}H_j >= 0. On
{th = 0, M > k} it is -k' + sum_j r_{0j}H_j. On {th = j} it is d_t U_j - r_{j0}H_j plus the local time terms. So we may take

    b = 1{th=0, M>k} [k' - sum_j r_{0j}H_j]^+ + sum_j 1{th=j}( r_{j0}H_j + C_1 ).

**Only B^- matters.** 0 <= U <= M + k_{n+1}, so U is dominated by an integrable variable. Localizing and passing to the limit,
for every stopping time tau with values in I,

    E U_tau = E U_{t_1} + E B^+_tau - E B^-_tau,                                         (7.3)

where E B^-_T < infinity is shown below. Also 0 <= E U_t - c = E[U_t - Y_t] = sum_j int H_j e_j dz <= del := k_{n+1} sigma^2/V
by (5.4). Taking tau = T in (7.3), E B^+_T <= del + E B^-_T. So for every stopping time tau with values in I

    E Y_tau <= E U_tau <= E U_{t_1} + E B^+_T <= c + 2 del + E B^-_T.                      (7.4)

**Bound for E B^-_T.** By Lemma 3,

    E B^-_T = int_I { int_k^infinity [k' e_0 - sum_j S_j^+ H_j]^+ dz + sum_j int S_j^- H_j dz + C_1 sum_j int e_j dz } dt.

By (5.3), S_j = rho_eps * s_j - beta_j rho_eps(.-y) - alpha_j rho_eps(.-X_j) - (theta/2)(z^2 p)'' + d_t e_j. Put

    N_j = beta_j rho_eps(.-y) + alpha_j rho_eps(.-X_j) + (theta/2)|(z^2 p)''| + |d_t e_j|.

Then S_j^- <= N_j and S_j^+ >= S_j >= rho_eps * s_j - N_j. With e_0 <= p this gives

    E B^-_T <= int_I { int_k^infinity [k' p - sum_j s_j H_j]^+ dz + sum_j int |rho_eps*s_j - s_j| H_j dz
                       + 2 sum_j int N_j H_j dz + C_1 sigma^2/V } dt.

- By (7.2) and sum_j chi_j = 1 on [k_1,R], the first inner integral is at most eta k' + k' D(t,R). Its integral over I is at most
  (k_{n+1} - k_1)(eta + max_I D(t,R)).
- The second term tends to 0 as eps -> 0 with eta, R, Delta fixed, by continuity of translations in L^1 and dominated convergence.
- H_j is 1-Lipschitz and vanishes at y and X_j when X_j > k, and alpha_j = beta_j = 0 when X_j <= k. So the first two parts of N_j
  contribute at most eps(alpha_j + beta_j), which tends to 0 as eps -> 0.
- (sigma^2/2)(z^2 p)'' = d_t p, so C_0 := max_I int |(z^2 p)''| dz is finite and depends only on sigma, t_1, T. As
  m theta = eta sigma^2/4, the third part contributes in total at most a constant (depending on sigma, t_1, T, k_{n+1}) times eta.
- int |d_t e_j| dz <= V^{-1}( int z^{-2}|d_t T_j| dz + theta int |d_t p| dz ) -> 0 as V -> infinity, the other parameters fixed.

Given eps_0 > 0, choose eta small, then R large, then Delta small enough for Section 5, then eps small, then V large, so that
2 del + E B^-_T <= eps_0. By (7.4), E Y_tau <= c + eps_0 for every stopping time tau with values in [t_1,T]. This is statement 4.
Stopping times with values in {t_1,...,t_{n+1}} are included and k(t_i) = k_i, so A <= c + eps_0 for a model in C, hence in J. With
A >= c from (1.1), the infimum of A over C, and over J, equals c. This is statement 1. []

No restriction on the position of the strikes was used: s = d2(t,k(t)) may have either sign.

## 8. Statement 5

**Attainment in J.** For q >= 1 let M^q be the model of Section 7 with eps_0 = 1/q, and Y^q_t = (M^q_t - k(t))^+. Let s < t in I and
let E be an event in the filtration at time s. The stopping time equal to t on E and s off E gives
E[Y^q_t; E] + E[Y^q_s; E^c] <= c + 1/q = E Y^q_s + 1/q, that is E[(Y^q_t - Y^q_s) 1_E] <= 1/q. Applying this to E^c and using
E Y^q_t = E Y^q_s = c gives |E[(Y^q_t - Y^q_s) 1_E]| <= 1/q. So |E[(Y^q_t - Y^q_s) xi]| <= 1/q for all F_s-measurable xi in [0,1].

Let S be a countable dense subset of [0,T] containing 0 and all t_i. The marginals do not depend on q, so along a subsequence the
laws of (M^q_t)_{t in S} converge in finite-dimensional distributions to the law of some (M_t)_{t in S}, and M^q_t is uniformly
integrable for each t. So in the limit M_t has law mu_t, and passing to the limit in E[(M_t - M_s) xi] = 0 and in the last bound,
with xi a bounded continuous function of finitely many earlier values, M is a martingale on S, and Y_t = (M_t - k(t))^+ is a martingale
on S n I, both in the natural filtration of (M_t)_{t in S}. For t < T let Mbar_t be the almost sure limit of M_u as u decreases to t in
S, u > t, and let Mbar_T = M_T. Then Mbar has a right-continuous version which is a martingale in the right-continuous completed
filtration (F_{t+}). Since mu_u -> mu_t, Mbar_t has law mu_t. For t in S, E[Mbar_t | F_t] = M_t, and both have the law mu_t with finite
second moment, so Mbar_t = M_t almost surely. So Mbar is a model in J. By continuity of k and uniform integrability,
Ybar_t = (Mbar_t - k(t))^+ is a right-continuous martingale on I in (F_{t+}). Optional stopping gives E Ybar_tau = c for every stopping
time tau with values in I. In particular A = c.

**No such model in C.** Suppose M is a model in C with E Y_tau = c for all stopping times tau with values in I. Then Y is a continuous
martingale on I. By Tanaka's formula, with L the local time of M - k at 0,

    Y_t - Y_{t_1} = int 1{M>k} dM - int_{t_1}^t 1{M_u>k(u)} k'(u) du + L_t/2.

So L_t/2 - int_{t_1}^t 1{M>k} k' du is a continuous local martingale of finite variation, hence 0. The measure dL is carried by
{M = k}. Integrating 1{M>k} against both sides gives int_I 1{M>k} k' du = 0 almost surely. But k' > 0 and P(M_u > k(u)) > 0, a
contradiction. This proves statement 5. []

## 9. Statements 2 and 3

**Lemma 4.** For c in (0,1) let k^c be the admissible vector with C(t_i, k^c_i) = c for all i. Then A_BS(k^c)/c -> n+1 as c -> 0.

*Proof.* By Section 3, k^c is admissible (0 < k^c_1 < ... < k^c_{n+1}). Let M be the Black-Scholes martingale, and stop at the first t_i
with M_{t_i} > k^c_i, or at T if there is none. Then

    A_BS >= sum_i E[(M_{t_i}-k_i)^+; M_{t_l} <= k_l for l < i] >= (n+1)c - sum_{l<i} E[(M_{t_i}-k_i)^+; M_{t_l} > k_l].

Let Q have density M_T, let w_i = sigma sqrt(t_i), and Z_i = (log M_{t_i} - w_i^2/2)/w_i. Under Q the Z_i are standard normal and jointly
Gaussian, and Z_l, Z_i have correlation r = sqrt(t_l/t_i) < 1 for l < i. With b_i = -d1(t_i,k_i), {M_{t_i} > k_i} = {Z_i > b_i}. So

    E[(M_{t_i}-k_i)^+; M_{t_l}>k_l] <= E[M_{t_i}; M_{t_i}>k_i, M_{t_l}>k_l] = Q(Z_i > b_i, Z_l > b_l).

*Size of b_i.* As c -> 0, k_i -> infinity and b_i -> infinity. Let R(x) = (1-N(x))/phi(x) = int_0^infinity e^{-xu-u^2/2} du. By
phi(d1) = k phi(d2), c = N(-b_i) - k_i N(-b_i-w_i) = phi(b_i)[R(b_i) - R(b_i+w_i)]. So c <= phi(b_i) R(b_i) <= phi(b_i)/b_i. For x >= 1,
-R'(x) = int_0^infinity u e^{-xu-u^2/2} du >= int_0^{1/x} u e^{-3/2} du = e^{-3/2}/(2x^2), so
c >= phi(b_i) w_i e^{-3/2}/(2(b_i+w_i)^2) for large b_i. Taking logarithms, b_i = (1+o(1)) G with G = sqrt(2 log(1/c)), for every i.

*Overlaps.* Z_i + Z_l has variance 2(1+r) under Q, so

    Q(Z_i > b_i, Z_l > b_l) <= Q(Z_i + Z_l > b_i + b_l) <= exp( -(b_i+b_l)^2/(4(1+r)) ) = c^{(2+o(1))/(1+r)} = o(c),

because 2/(1+r) > 1. So A_BS >= (n+1)c - o(c), and A_BS <= (n+1)c by (1.1). []

**Upper bounds.** Let X be J or C. For the vector v = (c_1,...,c_{n+1}), (1.1) reads |v|_inf <= A <= |v|_1, and P_2 = |v|_2. So
P_2/A <= |v|_2/|v|_inf <= sqrt(n+1) and A/P_2 <= |v|_1/|v|_2 <= sqrt(n+1). Hence F_X(P_2) <= sqrt(n+1). Also A_BS satisfies (1.1), and
|v|_1/|v|_inf <= n+1. Hence F_X(A_BS) <= n+1.

**Lower bounds.** Let P be any European-only rule and eps_0 > 0. For c in (0,1) take k = k^c. By Section 7 there is a model in C, a
subclass of J, with A <= (1+eps_0)c. The Black-Scholes model is also in C and has value A_BS(k). So

    F_X(P) >= max( P(k)/((1+eps_0)c), A_BS(k)/P(k) ) >= sqrt( A_BS(k)/((1+eps_0)c) ),
    F_X(A_BS) >= A_BS(k)/((1+eps_0)c).

Let c -> 0 and then eps_0 -> 0. By Lemma 4, F_X(P) >= sqrt(n+1) and F_X(A_BS) >= n+1. With the upper bounds, the minimum of F_X(P) over P
is sqrt(n+1), attained by P_2, and F_X(A_BS) = n+1, for X = J and X = C. This proves statements 2 and 3. []

## Numerical checks

The external script checks selected identities symbolically, namely: g' = 1 - hg and h'' = hQ in the proof of Lemma 1, starting from h' = -hg;
1/(k-y) = (1 + g/w)/k in Lemma 2; d_t p = (sigma^2/2)(x^2 p)'', in the variable v = sigma^2 t; the equality of the two forms of Gam_j
for z > x; the formula for H_j(t,x) for k < x < X_j; and, for these x, the identity s_j H_j = lam (k-y) chi_j p in (7.2), with the common
factor chi_j p taken out of both sides. The other identities are derived in the text and not checked symbolically, for example (0.1).
The program compares (3.1) only numerically, in double precision: at the 300 sampled pairs (t,k(t)) described below, the value of k'(t)
from (3.1) has to agree with a central difference quotient of k(t) within a relative error of 10^-4.

The program tests Lemma 1, (2.1) and Lemma 2 on grids in 50-digit arithmetic. It tests
(4.1) separately and only in ordinary double precision, with sigma = 1: for 300 sampled pairs (t,k(t)), with t in [0.01,1.5] and
|log k(t)| <= 3 sqrt(t), and 400 levels z between y and k(t) e^{4 sqrt(t)} for each pair, the ratio of the right side to the left side has to
exceed 1 - 10^-9. So this is a sampled test with that tolerance.

For n=1 the program also solves the linear program with only the two exercise-date laws fixed, at sigma^2 t = 0.04 and 0.16. Each law is
replaced by a law on finitely many nodes 0 = x_0 < ... < x_N < L, with x_N = e^{3.5} and L = e^4. Its call curve is linear between the
nodes, equals C(t,x_i) at x_i for i <= N, and is 0 from L on. The strikes k_1, k_2 are nodes. The masses are the changes of slope of this
curve, where the slope is -1 to the left of 0. Both curves equal 1 at 0 and 0 at L, so both laws have mass 1 and mean 1, and the two call
prices are exactly c. The curve is convex up to x_N because C(t,.) is convex. At x_N this needs the slope -C(t,x_N)/(L - x_N) of the last
segment to be larger than the slope of the segment before it. The curve of the later date is at least that of the earlier date at every
node, so the two laws are in convex order. The program checks the convexity at x_N, the positivity of all masses, the order at all nodes, and
mass, mean and call prices in 120-digit arithmetic; the last three are met with an error below 10^-100. The linear programs themselves are
solved in double precision with the solver's feasibility tolerances set to 10^-10. The program prints the largest violation of a constraint
by the computed plans (it has to be below 10^-8) and the largest duality gap divided by c (it has to be below 10^-6). So the computed minima are
approximations, not exact values. With 60 quantile nodes they agree with c within a relative error of 10^-4 at the strike depths tested. On
coarse grids the linear program at strike depth 3 exceeds c (by 5% with 36 quantile nodes), because the interpolated laws are not lognormal;
the excess disappears with more nodes, within the same tolerance.

The program also evaluates the lower bound of Lemma 4 for n=3, and builds a discrete analogue of Sections 5-7 in double precision. In that
analogue (sigma^2 t from 0.04 to 0.16, k_1 = 1) the test calls are repriced to rounding error, and A/c falls from 1.217 to 1.055 as the
construction is refined, against 1.255 for Black-Scholes. The proof does not depend on these computations.
