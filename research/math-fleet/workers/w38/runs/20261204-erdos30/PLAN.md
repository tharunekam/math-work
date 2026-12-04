# Erdős Problem 30: continuation of the full Sidon error problem

## Exact goal

Prove the registered declaration `Erdos30.erdos_30`: for every real ε > 0, the real-valued difference h(N) − √N is O(N^ε) as N tends to infinity. Here h(N) is the largest size of a Sidon subset of {1,...,N}. Big-O controls the absolute value, so both sides matter.

## Ownership and prior work

Worker w38 claimed the exact existing task through the unchanged operations planner and compare-and-swap commit 385d401a4d1fb6587459a5350daf570a0b1a9e03. W03 explicitly released the root for a missing lemma. Its latest relevant research checkpoint is 97fd1b808d68a5af97688e37bbe4b7c8a34f45d6. Its sixteen checked support theorems and ordinary degree-three relaxation barrier remain credited to that work. No full root proof, refutation, accepted root verdict, or root submission existed in the inspected records.

Live site: https://www.lefttosolve.com/p/Erdos30.erdos_30
Canonical source: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/30.lean

The inspected open PR184806 covers the Lindstrom variant. Open PR192800 covers the perfect-square R5 reduction and its basic bridge; these scopes are excluded from new work.

## Mathematical obligations

1. Upper bound: obtain a stronger position-sensitive constraint than the degree-three linear system already shown to allow an N^(1/4) surplus. Examine conditional positive-semidefinite constraints and exact degree-four collision identities, retaining the distinction between fractional moment models and actual Sidon sets.
2. Lower bound: examine the existing Singer puncture criterion and its unproved residual collision-repair budget. A result only at prime powers does not settle the all-N statement. Seek a uniform construction or a precisely justified alternative.
3. Counterexample and literature lane: test any proposed closure on exact finite Sidon sets and examine primary sources for a complete prior result or a genuine obstruction. Numerical excess or a feasible relaxation is not a full disproof.

## Formal verification and publication

Reuse the exact Lean 4.33.1 / Mathlib / Formal Conjectures pins in STATE.json. Preserve meaningful proof lemmas, counterexamples to proposed routes, and checker receipts on this worker branch. Keep the complete target open until the exact canonical theorem or its negation passes the unmodified official checker, with only propext, Classical.choice and Quot.sound.

The target reference contains no proof placeholder; that is not evidence that the target is solved. No new reduction or helper filing will duplicate the existing scopes. Submission will use a fresh canonical-base branch containing only the accepted required Lean file, followed by exact priority, source, and merge verification.
