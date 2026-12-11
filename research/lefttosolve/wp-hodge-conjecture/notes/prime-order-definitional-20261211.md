# Projective prime order and degree-zero replay (2026-12-11)

Native scheme run 48779404745 reached the complete candidate, and the range-membership cast error is gone. The remaining failure is the unavailable constant `HomogeneousIdeal.toIdeal_le_toIdeal_iff`. Pinned Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, `Mathlib/RingTheory/GradedAlgebra/Homogeneous/Ideal.lean` and `Mathlib/AlgebraicGeometry/ProjectiveSpectrum/Topology.lean`, define the two order comparisons by definitional equality (both comparison lemmas are proved by `Iff.rfl`). The new candidate uses `Iff.rfl` directly. This is a proposed repair, not yet a kernel verdict; all statements are unchanged.

Run 48779404857 again rejects DegreeZero on warnings, including sorry diagnostics, despite exit zero. The explicit-equality rewrite did not resolve the cause. Do not count any declaration in that module from this run. A serial native diagnostic invocation with `-j1 -DautoImplicit=false --json` on the exact source and a separate axiom audit is preferable to further speculative tactic rewrites. The strict verifier remains unchanged.

Run 48779404766 repeated exact-source H2 stock acceptance; no extra theorem credit. Archive bytes not independently replayed.
