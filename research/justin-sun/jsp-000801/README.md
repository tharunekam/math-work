# JSP-000801 / Erdős 963: dissociated subsets

This branch develops the unresolved exact logarithmic bound for arbitrary finite
real sets. The full problem has **not** been solved. No prize submission or award
claim has been made.

## Ownership and source scope

The exact research claim is [math-work issue 96](https://github.com/tharunekam/math-work/issues/96),
run `justin-jsp801-20261204-0544`, with the current lease on the
`agent-operations` branch. The user-directed parallel assignment was committed
at `88e5fc54a9917ef9491ee265bb441b1efc5038f6`; the separate JSP-000550 and
JSP-000899 research is not part of this lane.

For a finite set A of real numbers, write d(A) for the maximum size of a subset
whose distinct subsets have distinct sums. The explicit unresolved conjecture
is d(A) >= floor(log₂ |A|). The catalog also asks for an estimate of the
extremal function. The known asymptotic and its prior Lean formalization must
retain their original authorship; see `verified-core/AUDIT.md`.

The exact upstream declaration is in Google DeepMind's `963.lean` at
`d16f03e137d2500851930512c3f2d43ef5734279`. The 1965 paper's positive-sequence
context is distinguished from the later arbitrary-integer and modern real-set
formulations in the source audit.

## Current mathematical direction

The previous 16-positive-number idea is superseded by subsequent research.
Known bounds force a dissociated five-element subset in every 15-element
positive real set. The next case investigated here is 32 distinct positive
numbers with no dissociated six-element subset. Their positives and negatives
would give a counterexample to the exact 64-real-number conjecture. No such
configuration has been found.

Three complementary tasks are active:

1. Exact constraint and modular searches for a full counterexample, with
   independent validation of every candidate.
2. A kernel-checked generic finite-witness checker and transport to the original
   real-set statement. Known examples are regression cases, not new solutions.
3. Structural proof work, including explicit finite-height reductions and
   careful checks of suggested general induction arguments.

## Reproduction and interpretation

`search/cegis.py` learns only necessary signed-sum equalities from actual
dissociated subsets. Rational models are converted exactly to integers. Each
run preserves its own engine bytes, parameters, model sequence, learned index
sets and final SMT problem. A solver timeout or `unknown` is inconclusive. An
UNSAT result at a fixed cardinality would establish at most that case, subject
to independent certificate checking; it would not settle all cardinalities.

The first integer and rational attempts reached `unknown`, with no witness.
Their output remains in the run directories. The independent strategy explores
odd signed-sum spans and modular refinements. All numerical exclusions are
limited to the exact universes and bases recorded in their receipts.

The theory notes state supporting results and their proof dependencies. They
are not substitutes for a complete proof of the catalog conjecture. The `verified-core`
directory records which exact files have passed the kernel and their axioms.

## Delivery condition

A prize submission requires a complete original result, source-scope review,
the exact checked Lean source, an independent review of those bytes, and
appropriate attribution. The Justin legacy destination is
`TheJustinSunPrize/awards`; no OMA batch or publisher-ready marker is implied by
this research branch. Actual external acceptance will be recorded separately.

## First research checkpoint

The unrestricted finite-height reduction and its 32,199 refinement passed an
independent written review and exact arithmetic replay; they are not yet Lean
formalized. The four-generator conditional odd theorem has two independent
exact implementations. The strategy packet records the two-short-relation
constraint and the precise limits of its numerical exclusions. Neither result
settles the general five-generator case or the full problem.

## Second research checkpoint

`verified-wrapper` now includes the compiled bridge to the exact upstream
extremal function, its independent direct real-set version, and raw axiom
reports. These are conditional witness theorems; no 32-positive witness exists
in this checkpoint. The previously published 24-point example remains a test.

`theory/five-span` gives a maximum-sum basis reduction. Its fifteen final
families passed the separately implemented exact verifier in `theory-review`.
`review` independently checks every supplied rank-one color certificate and
all 179 two-row odd-feasibility decisions. `strategy/checkpoint2` records the
five-case specialization result. Its 66 cliques now passed the independent
checker in `planes-review/checkpoint`, without using the earlier interval search. `verified-regression` records the checked official f(48) example.
`theory/rank1` preserves a further producer computation
with the same pending-review status. These are fixed-dimension research
results and do not settle the original all-cardinality conjecture.
