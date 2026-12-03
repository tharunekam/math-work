# Independent review of the excess-30 positivity certificate

**Verdict: PASS for the stated ordinary mathematical theorem and finite-index
corollary.** No mathematical defect or missing hypothesis was found. This
review does not claim Lean verification or nonnegativity at every index.

## Exact reviewed artifacts

| Artifact | SHA256 |
| --- | --- |
| `POSITIVE_STRIP_EXTENSION.md` | `dbc71b3d09266a5a5ee50710cabc9d25af4a6e846221132a0c2f7f271d1d8efa` |
| `strip_certificate.json` | `964c7476c77ee4388bb12450c39065ae9c9a10598f15ced750456ec9b277fb6a` |
| `certify_positive_strip.py` | `1521734d4ec64d437eca80dd13ab4cb7d90a2975986aeb833e0270bac4638016` |
| `verify_strip_certificate.py` | `d2fd6e5afe4b0385b83a84794e9a0383a8e4b8b9dee9cc7d8074ea1d19b0e2d0` |
| `verification_result.json` | `e14aae421986c53e7b8fae2c01684478e34cc1364bf5279d1a5a7a85c6caf4ce` |
| Author's `MANIFEST.json` | `475e71097ead0afe64640b1970263cac4827579e1ef5d7038e51b0a076e56e7f` |

All recorded lengths, SHA256 values, and Git blobs match. The five earlier
input hashes also match the frozen source files and the certificate inventory.
The generator and verifier identities agree with the actual scripts.

The theorem reviewed is: for every even integer `r >= 2` and every integer
`0 <= delta <= 30`, the complete component `Q_(r,r+delta)` is strictly positive.
The corollary is: for every integer `2 <= n <= 34` and every prime `q > n`, the
literal catalog quantity `b(n,q)` is strictly positive. The component theorem
includes arbitrarily large indices; the complete-coefficient corollary has
the explicitly stated finite index range.

## Exact normalization and all admissible primes

The proof retains the catalog modulus `M_n = n*primorial(n)` and positive
scale `n*product_(prime p<=n)(p+1)`. Even logarithmic order cancels the signs,
and grouping ordered tuples into partitions produces precisely the
multiplicity factorials in `z_lambda`, with no extra order factorial.

Every prime factor of a divisor of `M_n` is at most `n`. Thus every admissible
prime `q > n` is absent from that divisor, and the normalized cyclotomic
identity supplies the reciprocal coefficients through degree `n`. The `d=1`
sign exception disappears in degrees `n >= 2`. The conclusion therefore
applies to every admissible prime, rather than one numerical choice.

For the local sum, the minimum part valuation is at most the valuation of
their sum `n`. The exponent `v_p(M_n)=v_p(n)+1` includes all potentially
nonzero terms through that minimum plus one; larger terms vanish. A prime
dividing none of the parts contributes exactly one after normalization,
because the order is even. These facts justify the cutoff and unused-prime
cancellation.

## Infinite tail from the finite polynomial certificate

Subtracting one from each non-one part gives a bijection with partitions of
the fixed excess. Their length `s` is at most `delta`. The strict condition
`r > delta` therefore ensures a one-part in every full partition. Its local
minimum valuation is zero, so each fixed excess pattern has a normalized
moment independent of even `r`.

Only primes dividing those fixed non-one parts can contribute nontrivially.
They already lie below the total index. Every additional prime entering the
ambient modulus or normalizer as `r` grows contributes one. The ones supply
exactly the factorial `(r-s)!`, proving the claimed identity
`r! Q_(r,r+delta) = P_delta(r)` throughout the strict tail, with polynomial
degree at most `delta`.

The chosen base `r0` is the first even integer strictly above `delta`. Every
allowed tail index is uniquely `r0+2t` for an integer `t >= 0`. The Newton
coefficients are those of `P_delta(r0+2t)`: the step is two in `r`, not one.
Its degree bound and `delta+1` exact evaluations determine its binomial-basis
expansion as a polynomial identity.

For nonnegative integer `t`, all `binom(t,j)` are nonnegative and the constant
one equals one. A positive constant Newton coefficient and nonnegative
remaining coefficients therefore prove strict positivity at every tail index.
All 495 stored coefficients satisfy the stronger strict positivity condition.
The argument does not extrapolate from positive sample values and does not
use the false claim that these basis polynomials are nonnegative at every
nonnegative real input.

The top coefficient check correctly includes the factor from step two:
the last Newton coefficient is `2^delta*delta!*B_(delta,delta)`, equal to one
for even excess and one third for odd excess. Those are the stored values.

## Actual boundary correction

At an even boundary `2 <= r < r0`, patterns with `s < r` contain ones and keep
their generic contribution divided by `(r-s)!`. Patterns with `s = r` have
no ones and use the actual finite moment. Patterns with `s > r` cannot occur
and are excluded.

The generator starts with the generic `s <= r` sum and adds
`H_(delta,r)-B_(delta,r)`. This correction has no missing factorial because
`(r-r)! = 1`. The separate verifier instead adds the `s < r` generic sum to
the independently computed actual `s=r` stratum. Both recover the complete
boundary component.

The certificate lists every even boundary below its tail base exactly once.
All 225 actual boundary values are strictly positive. All 1,222 nonzero
correction rows have the right excess, even length, distinct sorted patterns,
and exact difference `actual_weight - generic_weight`. Their aggregates
match the recorded boundary corrections. The metadata also record 14,318
no-one evaluations and 28,628 excess patterns.

The quoted excess-30, four-cycle correction and resulting component match the
certificate's exact rationals. The hypothetical ones-present value has not
been substituted for the actual no-one boundary value.

## Exhaustion and the complete-index endpoint

For positive excess the finite boundary and infinite tail exhaust all even
`r >= 2` without overlap or gap. Excess zero is handled separately by the
all-ones identity `Q_(r,r)=1/r! > 0`.

For `2 <= n <= 34`, the quadratic component is positive by the unconditional
earlier theorem. Every higher component has even `r >= 4`, so
`0 <= n-r <= n-4 <= 30`. The strip covers every remaining summand. The finite
sum is strictly positive, and its positive catalog scale preserves that sign.
The endpoint 34 depends on using the unconditional quadratic theorem; the
strip alone would immediately cover complete coefficients only through 32.

## Review scope and computational independence

The new proof, generator, standalone verifier, and relevant frozen local-moment
and excess helpers were read. The generator uses forward differences. The
standalone verifier uses a different partition enumeration, direct prime-power
Ramanujan sums, and coefficientwise equality in the ordinary polynomial basis.
Its reconstruction is an appropriate independent arithmetic algorithm.

This reviewer checked the proof construction, frozen artifact identities,
stored signs, exhaustive index ranges, correction-row arithmetic, and quoted
values. The separate direct Ramanujan reconstruction is assigned to the
parent reviewer and was not redundantly rerun here. The saved author-run PASS
is correctly labeled as arithmetic verification rather than peer review.

No source change is requested. This remains an ordinary mathematical result
with an exact arithmetic certificate. It does not assert positivity outside
the stated excess strip or complete index range, and does not claim a native
Lean check, official catalog acceptance, or a solution of the all-index sign
problem.
