# Finite divisor-test boundary for Erdős 647

## Exact scope

Let `D` be any fixed finite set of tested divisors. For an integer `m`, let

`T_D(m) = { d in D : d > 0 and d divides m }`.

There are arbitrarily large integers `n > 24` such that, simultaneously for every `1 <= k < n`,

`T_D(n - k) = T_D(k)` and `2 * |T_D(n - k)| <= k + 2`.

This is an unconditional theorem. It gives a precise limitation of a sieve that rejects an input using only the doubled count of its divisors in a fixed finite test set, even when every backward shift is tested. The associated paired set consisting of those divisors and their complementary divisors has cardinality at most that doubled count, so it cannot reject these inputs either. The Lean source defines this actual paired set and proves its cardinality bound.

It does **not** say that the actual divisor count `tau(n - k)` is at most `k + 2`. Undetected prime factors can make the actual count larger. It does not rule out arguments using input-dependent test divisors, further factorization, prime-tuple incompatibilities, or other global information.

## Proof

Choose `L = (max D)!`, with `max empty = 0`. Every positive element of `D` divides `L`. For any requested lower bound `A`, set

`n = (A + 25) * L`.

Then `n > A` and `n > 24`. If `1 <= k <= n` and `d` is a positive tested divisor, `d | n`, so `d | n-k` if and only if `d | k`. This proves the equality of tested divisor sets for all backward shifts simultaneously.

For every positive `k`, every proper divisor is at most `k/2`. Consequently

`tau(k) <= floor(k/2) + 1`, hence `2*tau(k) <= k+2`.

The tested divisor set is a subset of the full divisor set of `k`, which proves the stated inequality. Equality in the last inequality can occur (for example at `k=2,4,6`); no false strict version is used.

`FiniteDivisorBoundary.lean` implements the arbitrary finite-set form, including both finite-prefix and all-shift infinite-survivor conclusions. Compilation and axiom output must be read from the separately captured compiler receipt; this note does not assert a checker result by itself.

## Quantitative lower bound for a finite exclusion range

Let `L` be the least common multiple of the positive elements of `D`. It is positive, including when the test set is empty (the empty least common multiple is 1). The least multiple of `L` strictly greater than 24 is

`n = (floor(24/L) + 1)*L`, with `24 < n <= 24+L`.

This `n` survives all the paired-divisor tests above. Consequently, if this fixed paired-divisor sieve rejects every integer from 25 through `X`, necessarily

`lcm(D_positive) > X-24`.

The theorem is only a necessary condition on this precise certificate mechanism. It is not a bound on arbitrary computer programs, their input-dependent factorizations, or the size of a proof of the root conjecture.

## Conditional strengthening to actual finite-prefix bounds

A stronger assertion about the **actual** divisor counts follows from a precise open prime-tuple assumption. Fix `K >= 1`, let `L=K!`, and consider the finite family of linear polynomials

`f_k(t) = (L/k)*t - 1`, for `1 <= k <= K`.

The coefficient `L/k` is a positive integer. Each polynomial is primitive, irreducible, and has positive leading coefficient. The family has no fixed prime divisor: at `t=0`, every polynomial is `-1`, so for every prime there is a simultaneous nonzero residue. Thus Dickson's conjecture, or Schinzel's Hypothesis H, would imply arbitrarily large `t` for which all these values are prime.

For such `t > K+1`, put `n=L*t` and `p_k=f_k(t)`. Then

`n-k = k*p_k`, `p_k > k`, and therefore `gcd(k,p_k)=1`.

Multiplicativity gives `tau(n-k)=2*tau(k)<=k+2` for every `1 <= k <= K`. This is a conditional proof of arbitrarily large survivors of every fixed **actual** finite prefix, not a proof of a full Erdős 647 witness.

The missing assumption is simultaneous primality of an arbitrarily long admissible family of linear forms. No prime-tuple assertion is assumed silently in the unconditional Lean theorem. The source's `factorial_prime_tuple_prefix` proves the pointwise implication with all primality hypotheses explicit. Its `unbounded_actual_prefixes_of_prime_tuples` takes the exact unbounded prime-tuple assertion as a hypothesis, without introducing an axiom or invoking an unproved theorem.

The quantifiers also matter: `for every K, there exists n>K satisfying shifts through K` does not imply `there exists n satisfying every shift through n-1`. A compactness or limiting argument cannot make that exchange without a new theorem. The source formalizes a concrete countermodel using `P(n,k) := k+1<n`: every prefix works at `n=K+26`, but for every `n>24` the shift `k=n-1` fails. This countermodel concerns the abstract inference, not an assertion that the actual divisor-count conjecture is false.

## Source and verification boundaries

- Mathematical target: `FormalConjectures/ErdosProblems/647.lean`, pinned FC commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- The same source records Erdős's fixed-window question as a separate variant. Its informal source is <https://www.erdosproblems.com/647>.
- The pinned Dickson statement and the definitions of `BunyakovskyCondition` and `SchinzelCondition` were inspected. This note supplies an ordinary mathematical reduction to that conjecture; it does not import a proof of Dickson or claim the conjecture is established.
- No full root solution, official acceptance, prize eligibility, or upstream credit is asserted by this helper result.
