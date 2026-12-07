# Original compact-checker kernel receipts

The pinned Lean 4.33.1 Linux compiler accepted MemoResult, PackedMemo, and BundleInvariant on 7 December 2026. Each recorded command used one thread, a 750 MB Lean memory limit, and warningAsError. Every expected axiom report was present and contained only permitted standard axioms. Each fresh object passed the binary length check before its digest was recorded.

| Module | Wall seconds | Checked exports | Source SHA-256 |
| --- | ---: | ---: | --- |
| MemoResult | 63.264 | 1 | b71d0109c339e2f1218cd899467127ebac0a6bf3c199c22ca019a11c5020434d |
| PackedMemo | 7.893 | 3 | 903854ec21b774f83da2fc929330874d6d7aca4014712ac95f8f6eb6b9bd25dd |
| BundleInvariant | 16.200 | 4 | d844530af4a8cf50219079027309f822e582632726912b702e996e4b4e583edf |

MemoResult proves the Boolean final-cursor wrapper sound from the existing cache invariant. PackedMemo checks the compact byte, varint, cursor, and permutation reader definitions and three concrete examples. BundleInvariant proves that every complete neighbor batch preserves symmetry, the positive edges, and the vertex budget.

The complete 169,648-node concrete graph replay remains to be instantiated and checked by Lean. The existing full numerical certificate and independent physical replay retain their separate provenance.

The original prior 350 MB attempts are preserved under core-prior-limit. PackedMemo timed out there, while MemoResult produced a memory-limit failure. The same source bytes passed at the larger limit. BundleBounds produced a source diagnostic about unqualified natural-number order lemmas. That original failure is preserved under bounds-original-diagnostic, and the source now uses explicit Nat.lt_of_lt_of_le and Nat.le_trans. Its repaired kernel replay remains pending.

PackedMemo and BundleInvariant retained Elab.command trace output from the diagnostic invocation. The complete streams and actual exits are preserved alongside the JSON receipts.
