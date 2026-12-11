# Remaining pointwise gap for Sun's restricted four squares

Session `sess-20261211-2258-08fc`, 2026-12-11 UTC.

This is a mathematical assessment of the existing and newly prepared
interfaces. It is not a new Lean acceptance, a proof of the registered H2,
or a claim to another proof scope. Compiler and kernel status must be read
from the source-bound receipts for the individual modules.

## Exact registered obligation

The current [canonical reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA308734.conjecture.R1.lean)
defines `OMA.R_OeisA308734_conjecture_R1.H2` for every natural `n > 1`
with `4` not dividing `n`. Its antecedent asserts that every size-feasible
restricted offset leaves an inert prime of odd valuation in the residual;
its conclusion is `OeisA308734.A n`, the desired representation

    n = (2^a * 3^b)^2 + (2^c * 5^d)^2 + x^2 + y^2.

The two-square criterion makes that antecedent equivalent to failure of
the representation. A zero residual also contradicts the antecedent,
because zero has no members in `primeFactors`. Thus H2 is classically
equivalent to the full pointwise assertion on these 4-free inputs, not a
weaker finite leaf. Canonical H1 already supplies the two-square step.
See the existing [exact H2 analysis](../../../research/pointwise-representability/remaining-H2.md)
and [pointwise handoff](../../../research/pointwise-representability/quantitative-offsets/review/handoff.md).

## What the product certificates do and do not provide

Write `B = 9283 * 9311 = 86434013`. For a finite screened family `S`, put

    H = product of r in S,
    c_S(r) = gcd(r, product of s in S.erase r).

The product criterion proves that positive `h`, a genuine two-square
representation of `h*H`, and

    h * product of c_S(r) < B^card(S)

force a norm residual in `S`. The new application composes that result
with actual numerical witnesses. The row and exclusive-prime results
retain more information: if all rows fail, the multiplier has enough
distinct inert prime factors to pay the explicit progression bound.

There is an exact limitation on a bare existence goal for these
certificates. For any fixed finite screened family `R`, the following are
equivalent:

1. Some residual in `R` is a sum of two natural squares.
2. Some subset `S` of `R` admits a positive `h`, a norm certificate for
   `h*product(S)`, and the strict shared-factor budget above.

The implication from (2) to (1) is precisely the product criterion. For
the reverse implication, take a successful residual `r`, `S = {r}` and
`h = 1`. The product of its other rows is the empty product `1`, so
`c_S(r) = gcd(r,1) = 1`, and the budget is `1 < B`.
This argument includes the empty-family case: both existential assertions
are then false. Consequently, asserting only that a suitable subset and
small corrector exist reformulates the missing norm witness. Progress
toward H2 requires an independent construction or estimate for them.

## A shared-prime counterexample to stronger shortcuts

The two distinct primes `9283` and `9311` are already checked in
`lemmas/SunSharpResidualA639.lean`. Both are `3` modulo `4` and exceed the
finite sieve cutoff `9239`. Consider the abstract residual family

    S = {B, 9*B},    h = 1.

Both rows satisfy the finite screen: they are positive and `1` modulo
`4`, have 3-adic valuation respectively `0` and `2`, and have no tested
inert prime divisor. Neither is a norm, since the valuations at `9283`
and `9311` are odd. Nevertheless,

    product(S) = 9*B^2 = (3*B)^2 + 0^2

is a norm. Each shared gcd is exactly `B`. Hence the original strict
product budget is attained with equality, `B^2 = B^card(S)`, and the
exclusive-prime counts `U` and `V` are both zero. The progression bound
is the sharp `1 <= 1`. Existence of a product norm with `h = 1` alone
cannot force a successful row.

This abstract screened family is not asserted to be the full feasible
offset family of any input and is not a counterexample to Sun's
conjecture. The existing [product-norm notes](../../../research/pointwise-representability/product-norm/README.md)
also construct two actual feasible offsets at one input with the same
strict-boundary obstruction. Their original construction and authorship
remain unchanged.

## Boundaries and next required mathematics

The earlier [0538/137e handoff](../../../research/pointwise-representability/session-0538-137e.md)
and exact H2 notes explain the fixed-window CRT obstruction. Assign each
offset in a fixed finite box a separate sufficiently large inert prime,
and impose a congruence modulo that prime's square giving odd valuation.
Together with the required primitive residue class, CRT produces
arbitrarily large inputs defeating the whole fixed box. This excludes
that fixed-window proof strategy; it does not defeat all feasible offsets
at a growing input. A new approach must couple its window to the actual
input or supply additional arithmetic information.

The present numerical supply controls the count and finite screen of
distinct residuals. It does not guarantee small shared gcds, positive
`U` or `V`, a uniformly small correcting multiplier, or an upper bound
on the simultaneous large-prime obstructions. The new necessary lower
bounds do not contradict any established upper bound. The current very
large supply threshold also leaves an intermediate range of inputs to
be handled, beyond the earlier verified finite results.

A tractable further support theorem could quantify successful rows by
cancelling their norm factors from a global certificate and comparing
shared gcds in the remaining failed subset. It would still be conditional
on that certificate. No root-closing construction or pointwise signed
divisor-sum estimate is established here. The registered H2 and root
remain open.
