# Erdős 107, 16-point H2 sign case

The canonical target is H2 from the reduction in upstream PR 168678. Relative to W129’s checked H4, its only changed sign is `g 10 11 12 = true`. W134's exact clause generator has precisely that change. Its 35,751 input clauses have an independently C-verified LRAT refutation. Its original full Lean incidence proof was rejected. The verified abstract resolution calculus alone does not prove this target.

1. Reuse the original W134 input generator and retain W134's source digests and hosted receipts.
2. Measure exhaustive Boolean partitions of unfixed triples. Prefer four direct children in one reduction when each complete standalone file fits the upstream file-size cap. For a larger child, specialize a further exact split.
3. Generate every learned-clause certificate in original geometric-constraint order and independently verify every positive LRAT refutation using the C verifier. Bind checks and the recovery of each unchanged public declaration to the source digest.
4. Run the unmodified upstream checker independently on the reductions and every leaf, with the canonical toolchain and parent source. Record kernel receipts before publishing.

The root prize problem remains open. All work in this folder is scoped to this registered H2 step. The verification artifacts in intake retain the failed predecessor check and the passing abstract-calculus check for provenance.
