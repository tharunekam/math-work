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
