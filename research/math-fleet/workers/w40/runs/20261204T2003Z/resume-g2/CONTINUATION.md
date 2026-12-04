# Erdős 107 finite coloring case

The target is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`. The official source skeleton still has one placeholder. Canonical reduction blob `bbf68921225f11cb14b6ef57171b2ef4841fdd2f` matched upstream main at `e96059cd712c0485b7881be7211deb3d0b3f41e4`. This is a finite hypothesis about colorings of triples on 16 points. Its proof would discharge one step of the larger conjecture.

## Modular proof

The kernel-checked theorem in `assembly/Cover.lean` combines 150 specific geometric implications via 149 exhaustive Boolean splits. The forest encoder checks each path’s full signed orientation list, each parent and each variable’s ordered triple. The final constructor calls the geometric leaf theorems on exactly their branch hypotheses.

The geometric checker in `rup/` translates each original clause into a consequence of the packet condition and the negation of the required geometric outcome. Its generated implications use ordinary Lean terms. See `rup/semantic-checked/` for concrete accepted cases and their receipts. A raw CNF refutation alone proves a different, intermediate theorem.

[Geometric case builds and assembly](https://github.com/tharunekam/math-work/actions/runs/47439512078) · [Raw certificate cross-check](https://github.com/tharunekam/math-work/actions/runs/47438239299)

Collect actual job outcomes before repeating work. Each geometric shard stores source, compiled modules and receipts. After all shards pass, `assembly/compile_complete.py` checks completeness, source and module hashes, then compiles the root. The hosted assembly uses the literal H1 declaration pinned by its Git blob. Its default local mode imports the canonical reduction directly. The official single-file checker remains a separate deliverable.

## Compact proof

Lean's CNF exporter reproduced all four external case inputs, including all 35,750 rows per case. The independent bit-parallel program in `parallel/` used each bit position to represent one full coloring-decision path and refuted all 344,217 paths in 20–23 sweeps per case. The Lean modules `Board`, `TreeRows` and `ParallelCheck` establish that every Boolean valuation selects a compatible row, propagation preserves its truth assignments, and a check that refutes every row implies unsatisfiability. The four concrete whole-case kernel computations are outstanding.

The `packing/` generator and compiled Lean decoder reproduce every split symbol and leaf. A signed token's absolute DIMACS variable is one-based. Transfer it to the zero-based dense CNF via subtraction of one. Preserve the sign when assigning the positive and negative subtrees. The decoder's transport test and the propagation soundness theorems each require a separate successful concrete kernel computation before they imply the target.

Next actions are to fix any real CI failures, preserve the complete modular proof receipts, connect the compact data to the proved checker and run official lint and `tools/check.sh` on the unchanged canonical target. A clean upstream submission requires the official accepted verdict. The worker has not filed a new upstream PR for this target.
