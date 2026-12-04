# Independent review of the adaptive divisor boundary

**Result: PASS for the exact internal theorem and its matching clean receipt.**

Reviewer: `/root/local_toolchain`. The result concerns selected divisors and
their complements under an eventual logarithmic cap. It makes no assertion
that the actual divisor counts of a surviving endpoint satisfy the full
Erdős 647 budget. No duplicate compilation was performed for this review.

## Exact reviewed artifacts

| Artifact | SHA-256 |
| --- | --- |
| `local-boundary/AdaptiveDivisorBoundary.lean` | `5a16774ecf7256ca8556a874ea756252be5d77e912332b7d0dbf884821f33a63` |
| `local-boundary/AdaptiveDivisorBoundary.receipt.json` | `1270bdc305a181617f691ebddf469c3e2a450b28e8b8c48e01846acac9cded19` |
| `local-boundary/AdaptiveDivisorBoundary.stdout.log` | `4f91ae0e3acb4e6fee603b6d6034efaf43f14ac3186a6db8f922affd5d3ab74f` |
| `local-boundary/AdaptiveDivisorBoundary.status.json` | `da769c91b5a58f73f8e5d929f46c8f98991f78d3357d54e5b3d43b9f82638a7d` |
| Copied core source `local-boundary/FiniteDivisorBoundary.lean` | `4b02201ba16696fd4f0e59c18c607a0684c754e49215a12d26fadb64c1016f87` |

The two copied core blocks are byte-identical to their occurrences in the
previously verified finite-boundary file. Their hashes are
`dc7c406221ae7c3ab1beedb285ec350d2bfb2dd6eece76a0a598139cfbad25b6`
(2,799 bytes) and
`0aaa299bba5d926cbde93a41fd885a960da332f4e3e78c01bcb5284783cf26d6`
(1,007 bytes), matching the status record.

## Verification receipt

The source, status, and receipt hashes match. The saved raw stdout exactly
matches the receipt. The strict command was:

```sh
bash /workspace/scratch/98d29b06f1da/run-lean.sh lean-direct \
  -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false \
  /workspace/scratch/98d29b06f1da/math-work/research/math-fleet/workers/w13/runs/20261204T0600Z/local-boundary/AdaptiveDivisorBoundary.lean
```

It exited zero in 12.352620375 seconds, without timeout or source changes.
The stdout has no warning, error, or `sorryAx`. All nine expected named
declarations have axiom reports containing only `propext`,
`Classical.choice`, and `Quot.sound`.

The toolchain is Lean 4.33.1, compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, FC
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.

The final bytes differ from the preceding successful-but-warning source
only by renaming the recursive definition's condition binder to `_hb` and
using that name in the termination proof. The earlier Chebyshev draft's
timeout is retained separately; it is not used as evidence for this proof.

## Prime-removal recursion

The endpoint construction is

`M(0) = 1`, and `M(b) = primorial(b) * M(b / 2)` for positive `b`.

Natural division by two strictly decreases a positive index, so the
definition is well-founded. Positivity follows by induction from positivity
of each primorial and the base value one.

For `0 < d ≤ b`, the case `d = 1` is immediate. Otherwise take
`p = minFac(d)`. The proof has `p` prime, `2 ≤ p ≤ d`, and `p ∣ d`.
Consequently `q = d / p` is positive and at most `b / 2`. Strong induction
gives `q ∣ M(b / 2)`, while `p ≤ b` gives `p ∣ primorial(b)`. Multiplying
these two divisibilities gives `p*q ∣ M(b)`, and exact divisibility gives
`p*q = d`.

This step does not assume that `p` and `q` are coprime. Removing one prime
factor at every recursive level correctly accommodates prime powers and
repeated factors. The zero input is excluded by the positive-divisor
hypothesis.

For positive `b`, using `d = b` shows `b ∣ M(b)`. Since `M(b) > 0`, this
implies `b ≤ M(b)`. Unboundedness does not depend on claiming that consecutive
values of `M` are strictly increasing.

## Exponential and logarithmic bounds

The pinned Mathlib primorial bound and induction give

`M(b) ≤ 4^b * 16^(b/2) = 4^(b + 2*(b/2)) ≤ 4^(2*b) = 16^b`.

The middle inequality uses `2 * floor(b/2) ≤ b`, so it holds for odd as well
as even indices. The base case is `M(0)=1=16^0`. All exponents and logarithms
in the Lean source are natural-number operations.

Monotonicity in the logarithm's argument then gives
`Nat.log 16 (M(b)) ≤ b`. This is the correct direction: every tested positive
divisor under the endpoint logarithm is at most `b`, and therefore divides
`M(b)`. A lower bound on the logarithm would not supply that implication.

## Arbitrary endpoint and shift dependence

The principal theorem quantifies over an arbitrary function
`D : ℕ → ℕ → Finset ℕ`, and an arbitrary threshold `N`. Its cap hypothesis
is required only when `N < n`; there are no monotonicity, computability,
periodicity, or fixed-library assumptions on `D`.

Given any requested lower bound `A`, the proof chooses
`b = A + N + 25` and `n = M(b)`. The established lower bound `b ≤ n` gives
`A < n`, `N < n`, and `24 < n`. At this one endpoint, every positive member
of every permitted `D n k` divides `n`, since its cap is at most `b`.
Thus the same endpoint works simultaneously for all positive shifts below
`n`; no exchange of a finite-prefix quantifier with an infinite one is made.

For `k ≤ n`, any tested positive divisor of `n` divides `n-k` exactly when
it divides `k`. The copied core proves this with the necessary subtraction
bound. The tested divisors at shift `k` are therefore a subset of the actual
positive divisors of `k`. The elementary inequality
`2 * card(k.divisors) ≤ k + 2` follows by putting every proper divisor in
`[1, floor(k/2)]` and adding `k` itself.

The paired set is a union with a complementary image, so its cardinality
is at most twice the tested cardinality. This upper bound does not require
the two parts to be disjoint or the complement map to be injective: overlap
can only make the count smaller. Combining the two bounds proves the
paired budget at every shift. Unboundedness in `A` gives an infinite set
of surviving endpoints.

## Edge cases and corollaries

The final infinite-set statements require `0 < k < n`, so every represented
predecessor `n-k` is positive. The more general helper allows `k=n`, where
the defined paired set may include zero, but the final interpretation as
actual positive divisor tests never uses that endpoint. Zero may be present
in a test library; `testedDivisors` explicitly removes it.

The separate-cap corollary composes `d ≤ B(n)` with
`B(n) ≤ Nat.log 16 n`. The base-256 corollary has the correct monotonicity
direction: `Nat.log 256 n ≤ Nat.log 16 n`, so the base-256 cap is weaker in
what it permits a test to inspect. All nine audited theorem closures remain
within the standard axiom set, including the corollaries and the eventual
cap theorem.

## Scope and consequence for further work

The result excludes a proposed uniform rejection method whose counted
divisors are capped as stated, even when the library adapts to both the
endpoint and shift. Nonnegative weighted sums of the same bounded paired
counts also cannot exceed their summed budgets at the constructed
endpoints. That consequence is an elementary order observation, not an
additional formal theorem claimed in the file.

Divisors above the cap remain unrestricted. The theorem neither constructs
a canonical Erdős 647 witness nor proves that every endpoint fails. It does
not exclude larger adaptive libraries, exact divisor counts, or another
uniform estimate. No blocking mathematical, quantifier, edge-case, or
provenance defect was found in the exact reviewed source.
