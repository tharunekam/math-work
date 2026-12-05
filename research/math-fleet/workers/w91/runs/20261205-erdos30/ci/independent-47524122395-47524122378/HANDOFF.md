# Independent aggregate and spacing diagnostic checkpoint

Original W91 source efc9ee8a0ed9a62b872e402a3a81a144dfc70920; both original ZIP digests, 208 compiler-log digests and 149 compiled-object digests independently rehashed. Both runs' independent VerifiedTransportGuard passed the same 13 declarations, not 26; no full guard success or prize theorem. The exact guard source was compared to the receipt and the complete stdout parsed. Source digests for all other modules are recorded by the hosted receipts, not all independently fetched here.

The three candidate files are complete source replacements against their exact original blobs in audit.json. They address actual compiler diagnostics, but are **not Lean-verified**. Apply only to the matching original file or reconcile with the active owner first. In particular, SingerCyclicDeficit uses an explicit definition change and exact integral_sub equality instead of a failed rewrite; SingerGapProfile fixes the subtraction under the finite-sum binder and Nat cast normalization; CyclicLagCrop fixes the same cast normalization and uses fresh witnesses in image membership extraction.

BoseCoveredSpacing additionally needs transport along hK before creating dependent ZMod equivalences. Clear heq once hK is proved, substitute q with Fintype.card K at that stage, and formulate the remaining hM and NeZero facts with this cardinality. Avoid trying to simp a dependent ZMod index after the existential label has been created. This is a candidate strategy only.

EisensteinUnboundedDefect: normalize the negated target sum to the exact same ZMod m expression as hbound; derive |E-(k-1)| < 3R, then explicitly prove B+1 ≤ E and E < B+6R+7, use Int.toNat_of_nonneg for i=toNat(E-B-1), and discharge bounds by omega. Remove the tactic after the already closed goal at line 17. These are proposed proof repairs, not checked declarations.

The full logs and original archives are preserved in the independent downloadable audit. No active source ref or lease changed. Integrate only after the owner checks current source.
