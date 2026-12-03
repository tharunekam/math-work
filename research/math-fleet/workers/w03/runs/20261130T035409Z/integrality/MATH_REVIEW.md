# Independent mathematical review: weighted divisor parity

Reviewer: `/root/integrality_review` · Date: 2026-11-30 UTC.

**Verdict: approve the mathematical statement and argument at the exact source and guard hashes below.** This review makes no compiler, elaboration, tactic API, Lean kernel, or catalog-acceptance claim.

| File | SHA256 |
|---|---|
| `WeightedDivisorParity.lean` | `c896d2b74f358f8f9bcd7519d03038078728fc75e9de56095963e5d7c39bce41` |
| `WeightedDivisorParityGuard.lean` | `3bf37b9a83049d5a7d43f3681a87f4fc859a03c21906252ca19d0b28d93315d1` |

## Exact mathematical assertion

For a positive integer `M`, a prime `p` dividing `M`, and an integer-valued function `A`, assume:

- `A(d)=0` for every divisor `d` of `M` divisible by `p^2`.
- `A(pu)=A(u)` for every divisor `u` of `M` not divisible by `p`.

Then

\[
\sum_{d\mid M}\frac Md A(d)
=(p+1)\sum_{\substack{u\mid M\\p\nmid u}}\frac{M}{pu}A(u).
\]

All quotients in this formula are exact integer quotients. If `p` is odd, the left-hand integer sum is even.

## Why the supplied argument is correct

Let `S` be the `p`-free divisors of `M` and `T={pu:u in S}`. Primality, `p|M`, and `u|M` imply `pu|M`: after writing `M=uv`, the condition `p` not dividing `u` forces `p|v`. Thus `T` really is contained in the divisor set even when `p^2|M`.

The sets `S` and `T` are disjoint. Their union contains exactly the divisors with valuation zero or one at `p`; every other divisor is divisible by `p^2`, and its weighted term vanishes by hypothesis. Multiplication by `p>0` is injective, so the sum over `T` can be reindexed by `S` without multiplicity.

For `u in S`, positivity of divisors and `pu|M` justify the exact identity `M/u=p*(M/(pu))`. The two terms indexed by `u` and `pu` therefore sum to `(p+1)*(M/(pu))*A(u)`. Factoring the constant across the finite sum gives the first public theorem. The parity corollary follows from the evenness of `p+1` for odd `p`.

The argument does not assume that `p` appears only once in `M`. Divisors containing higher powers of `p` are covered by the explicit vanishing hypothesis.

## Guard intent and scope

The two guard examples use the fully qualified names `A086811Review.weighted_divisor_pairing` and `A086811Review.weighted_divisor_sum_even`. They instantiate the intended standard `Nat.divisors` indexing, natural-number exact quotients cast to integers, and standard integer parity assertion. At the mathematical statement level, the guard has the same hypotheses and conclusions as the source. Its execution/import arrangement is a separate implementation concern.

This matches the pairing in `integrality-review/REVIEW.md`, section 4. That review's section 5 concerns boundary indices and is not proved by this helper. The helper assumes the vanishing and equality properties that the cyclotomic partition argument must establish separately. It does not establish the coefficient expansion, the auxiliary-prime normalization, existence of a missing odd prime, the boundary values, or nonnegativity.

**This is an isolated arithmetic helper and does not close the full A086811 catalog conjunction.** Any compilation or kernel verdict must be reported from an actual execution receipt, independently of this mathematical review.
