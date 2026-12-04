# Vega13 H2 proof progress

The exact target remains in progress with one unresolved final theorem in Candidate.lean. No complete target proof or upstream submission is claimed.

## Kernel-verified support

- `support/WitnessCore.lean` proves the finite-graph fill-one-vertex witness and its ordered quadratic cost identity, then derives the half-mass and homogeneous certificate interfaces.
- `support/VegaGraph.lean` proves symmetry and irreflexivity of the exact 13-vertex adjacency, validates 21 independent sets, derives homogeneous independent-set and pentagon constraints, and expands the weight sum.
- Both files compiled under Lean 4.33.1 and the exact pinned Formal Conjectures / Mathlib dependencies. The receipts record exit zero and only `propext`, `Classical.choice`, `Quot.sound`. VegaGraph has one nonblocking tactic-style warning, retained transparently in its receipt.

## Remaining mathematics

Find an exhaustive low-cost witness cover for all nonnegative normalized weights satisfying the exact H2 hypotheses. Numerical LPs are discovery tools only. Final regional identities must be rational and checked by Lean. A regional pair-and-crown construction is under parallel development.

## Coordination

Post-claim fleet race audit found only w22 for this exact target. The separate w17 claim concerns a different 16-vertex graph. Historical mo-393297 tracking was marked blocked as a withdrawn duplicate through the unchanged central planner; no other active task was altered.

## Pair-region milestone

`support/PairRegion.lean` proves an exact polynomial bound for F={p2,p3,t0,t2,t3,t5,t6}, partial vertex t7, when the core-pair mass u is at least11S/50 and at mostS/2. Its five-term rational certificate verifies all91monomial coefficients and the Lean kernel checks the identity by `ring`. Endpoint feasibility and exhaustive domain coverage remain separate obligations.

Numerical polytope discovery found2061vertices of the38linear constraints and tested all fractional endpoints on these plus2000convex-combination samples. The largest observed minimum ordered cost was1/25 on degenerate five-cycle boundaries. This is search evidence only, not exact vertex enumeration or proof of coverage.

## Scaled-crown construction

`support/CrownCore.lean` proves a generic half-mass construction taking full isolated core mass and scaling two bipartite crown classes to fill the remainder. It proves both the exact ordered crown energy and the Mantel upper bound, including the zero-crown edge case. All five audited lemmas compile cleanly with the standard three axioms. The exact-energy interface retains missing-edge improvements for the remaining region search.

The official canonical prerequisite and all 8,991 dependency jobs completed successfully under the pinned toolchain. Existing upstream style warnings did not prevent this dependency build; this is not a final candidate checker receipt.
