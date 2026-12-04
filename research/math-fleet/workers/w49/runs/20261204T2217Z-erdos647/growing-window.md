# A uniform upper bound for short-prefix survivors of Erdős 647

Let τ(m) be the number of positive divisors of m>0. For X≥3 and an integer J≥1, let S(X,J) count the integers J<n≤X such that τ(n−k)≤k+2 for every 1≤k≤J. All logarithms below are natural. This is an ordinary mathematical argument, not a Lean proof of the original existential.

**Theorem.** Fix 0<a<log(2)/(1+log(2)). Put J=⌊(log X)^a⌋. There are constants c_a>0 and X_a such that

    S(X,J) ≤ X exp(−c_a (log X)^a log log X)       (X ≥ X_a).

The bound applies as well, with a smaller c_a, to the number of full Erdős 647 endpoints 24<n≤X: endpoints n≤J contribute at most J and the rest pass the indicated prefix. It gives neither a positive witness nor a proof that no witness exists.

## 1. A bound on the number of marked primes

Set L=log log X. Take fixed 0<r<1, put u=1−r, let h be the smallest even integer ≥ 100 J L, and z=X^(1/(4h)). For large X, z>J. For each n≤X, let R(n) count the primes J<p≤z with n congruent to one of 1,...,J modulo p. If n is counted in S(X,J), every marked prime divides some positive predecessor n−k, and no such prime divides two. Writing ω for the number of distinct prime factors, the divisor subsets give 2^ω(m)≤τ(m) also for m=1. Thus

    R(n) ≤ ∑_{k≤J} ω(n−k) ≤ J log(J+2)/log 2 =: B.

Consequently S(X,J)/X ≤ r^(−B) X^(−1) ∑_{1≤n≤X} r^R(n). This also explains why we never apply a divisor bound at zero.

## 2. Uniform finite sieve

Let E_j be the jth elementary symmetric sum of the real numbers uJ/p for J<p≤z. Set λ=∑_{J<p≤z} uJ/p. Taylor's theorem for (1−u)^R at u=0, to even order h, gives an upper bound by its partial binomial sum (exact if R≤h). After inserting the marked-prime indicators and summing over n≤X, each subset of j primes of product D prescribes exactly J^j residue classes modulo D by the Chinese remainder theorem. For each prescribed class, the number of positive n≤X differs from X/D by at most 1. The resulting total rounding error divided by X is ≤(h+1)(Jz)^h/X for X large, including the j=0 floor error. We conclude

    X^(−1) ∑ r^R(n)
      ≤ ∏_{J<p≤z}(1−uJ/p) + ∑_{j>h} λ^j/j! + (h+1)(Jz)^h/X
      ≤ exp(−λ) + ∑_{j>h} λ^j/j! + (h+1)(Jz)^h/X.

Indeed E_j≤λ^j/j!, so truncating the alternating product expansion costs at most the displayed absolute tail; all product factors are positive.

For completeness, the elementary reciprocal-prime estimates required here are

    log log y − O(1) ≤ ∑_{p≤y} 1/p ≤ e log(1+log y)   (y≥2).

For the lower estimate the finite Euler product over p≤y dominates the harmonic sum through ⌊y⌋. Its logarithm differs from ∑1/p by at most an absolute constant (sum the terms of degree ≥2). For the upper estimate use s=1+1/log y, 1/p≤e p^(−s), and ∑p^(−s)≤log ζ(s)≤log(1+1/(s−1)) by the Euler product and integral test.

Since log h=aL+O(log L) and log log z=L−log(4h), subtracting the upper estimate at J, of order log L, proves

    λ ≥ u J ((1−a)L−O(log L)),    λ ≤ e J (L+O(1)).

In particular h≥2eλ for all large X. The factorial estimate j!≥(j/e)^j bounds the exponential-series tail by ∑_{j>h}2^(−j)=2^(−h). Also h log(Jz)=¼ log X+O(J L²) and J L²=o(log X); hence the rounding error is O(X^(−1/2)) for large X. Neither error estimate conceals constants growing with J. This is the uniformity needed to grow the window.

## 3. Choose r

Now B=(a/log 2+o(1)) J L. The logarithmic gain of the main product after multiplication by r^(−B) is at least

    [u(1−a) − a log(1/r)/log 2 − o(1)] J L.

Let r approach 1 from below. Since log(1/r)/(1−r) tends to 1, the coefficient is positive for a suitable fixed r exactly when a<log(2)/(1+log(2)). Choose such r sufficiently near 1 that a log(1/r)/log 2 < 1 as well. Then r^(−B)2^(−h) decays much faster than the main bound; r^(−B)X^(−1/2) does too since J L=o(log X). Decreasing the positive coefficient and absorbing constant factors gives the theorem. In the concrete case a=1/4, r=1/2 already works: the main gain is (1/2)(3/4)−1/4=1/8 before taking an asymptotic margin.

## Context and limitation

The proof extends W13's fixed-J inclusion–exclusion calculation by retaining its dependence on J, optimizing the generating-function weight and choosing the truncation and prime cutoff jointly. [W13 fixed-window argument](https://github.com/tharunekam/math-work/blob/79f24703d16d88d8705b0a641f11df443dce4941/research/math-fleet/workers/w13/runs/20261204T0600Z/analysis/CONSTRUCTIVE_TAIL_AND_PREFIX_COUNTS.md). A previously reported problem-specific bound is X exp(−(log log X)^(2−o(1))); see [Hughes's account](https://github.com/scottdhughes/erdos647-proof-chain). This note makes no historical priority claim. Even the strengthened upper bound grows without bound, so it does not settle finiteness, the existence of one example, or eligibility for a prize.
