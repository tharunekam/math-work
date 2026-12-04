# Root review of the frozen results

This review checks written mathematics and code already produced during the continuation. It is not an official Lean checker receipt and does not establish target ownership or upstream acceptance.

## Analytic arguments

The root read the full two-prime classification, fixed-support bound, and Euler-reciprocity manuscript. The positive-remainder identity and its exponent cases in the two-prime proof are valid. In the f = 1 case, the implicit step H | q−1 follows from gcd(H,LH+1) = 1. The final congruence forces j = 2, giving exactly the conjectured primes.

For the fixed-support bound, the proxy denominator divides the claimed product. A saturated prime contributes negative 2-adic valuation, while all resolved Euler contributions together contribute at most one; hence a proxy with saturation cannot equal (k+1)/k. A proxy without saturation has denominator coprime to k. The telescoping product bound, event-order induction, and logarithmic exponent estimate follow. The malformed parentheses in the displayed logarithm formula were corrected; no mathematical assertion changed. The current structural manuscript's SHA-256 is `7e6dc5fd31dde727c32647c79b8f125fd7d4945933969881f9cb4dc3f7fb4c1a`.

The root also checked both general Jacobi identities, the removal of the square cofactor from the residue test, and the stronger restrictions on every prime dividing the two odd parts of the Euler divisor sum. The k = 3 residue tables follow, including the exclusion of f = 9 or 13 modulo 16. The separate reviewer in `residual/euler-reciprocity-review.md` is independent of the manuscript's author. No bound on the square cofactor follows from these local conditions.

## Enumeration

The root read the baseline enumerator and both optimized final-prime branches. A proper unitary cofactor must have kσ(a) < (k+1)a. The sign-based prime and exponent bounds are necessary, the minimum-power floors preserve coverage, and the final single-power equation is exact. The optimized last-prime intervals follow from the stated strict rational inequalities. These checks support coverage only for each completed pair of k and distinct-prime count. The independent source audit records the exact versions it reviewed.

The root's own completed baseline runs have source SHA-256 `3dfec1cd38c4aef42854579cdf8c106dc6bfd4baa6124cec3eb4a88fcf3b5a2f`:

- k = 3, three distinct primes: 222 recursive nodes, no solutions.
- k = 3, four distinct primes: 115,050 recursive nodes, no solutions.

The author's five-prime k = 5 completion is separate from the interrupted five-prime k = 3 and k = 7 work. The latter must not be reported as completed exclusions.

## Residual (4,9,2) calculation

The exact quadratic completion criterion follows by dividing K by L: any positive integer root must be floor(K/L)+1, and the remainder equation is equivalent to the original quadratic. The root checked the rational-slope limit, its parity contradiction for bounded d, the resulting displacement inequality, the diagonal constants, and the small-r inversion algebra. These estimates all have the scopes stated in the manuscript; they do not exclude arbitrary unbounded pairs.

The C++ program implements the stated reduced ranges with an integer sieve and an exact GMP final equation. Its fixed-width intermediates remain within their stated widths on the supported range; the small-r size filter precedes the relevant 64-bit remainder products. Coverage of original solutions depends on the earlier large-/small-r reductions cited in the restored research. Those prerequisites were not freshly fetched or re-proved during the GitHub backoff. This is therefore a review of the implementation and current derivations under those explicit prerequisites, not an independent new proof of every inherited reduction.

## Limit of the record

There is no complete proof or counterexample for McCranie's conjecture here. There is no claim of novelty, cash-prize qualification, Lean verification, or accepted upstream submission. The public target owner must review the evidence and acquire the appropriate live ownership before further target development.
