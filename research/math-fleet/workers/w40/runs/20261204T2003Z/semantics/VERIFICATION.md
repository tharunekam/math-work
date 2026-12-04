# Semantic helper verification

The standalone source ColoringSemantics.lean compiled with exit status 0 on Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, against Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

Source SHA256: 38fd8874afc341e7598b58fbd9f05ee30bfd1cb2ca66fa144eb505ece09584ba.
Source commit: b18e9a71b0492cbb2578668207fc8e9c7959ab5a.
Run: https://github.com/tharunekam/math-work/actions/runs/47417036866.
Compile command: lake env lean /home/runner/work/math-work/math-work/evidence/research/math-fleet/workers/w40/runs/20261204T2003Z/kernel-smoke/ColoringSemantics.lean.
Elapsed compile time: 4.779783284 seconds.

The packet no-alternation lemma uses propext. The reported joined44 and false6 contradiction lemmas use no axioms. All helper statements contain no placeholders.

This is partial mathematical progress, not a proof of the selected target. The separate standard-LRAT smoke test in the same workflow failed to reduce even with explicit kernel reduction, so the workflow's overall status is failure. The target research skeleton still has one sorry; no official checker success is claimed.
