# E107 exact source repair: independent review

Status: **PASS_EXACT_SOURCE_REPAIR_REVIEW_STOCK_PENDING**.

The three owned candidate files were independently read and hashed against the preserved original Git blob identities. The sole difference is the ten-byte insertion `all_goals ` in Root.lean at line 2817. Reversing that insertion reproduces all 330,542 original bytes. Child.lean and Leaf.lean are byte-for-byte identical to their preserved originals.

The historical stock verdict contains exactly three `No goals to be solved` errors at line 2817, column 84. Its official verdict remains rejected, with exit code 1 and `sorryAx` in the failed elaboration's axiom report. The source repair changes the final tactic to run over remaining goals, so an already closed case no longer requires a goal for `grind`. This mechanism is justified by the preserved diagnostics; its success still requires the full existing stock and kernel gates.

All comments, credits, imports, option declarations, final theorem signatures and public hypotheses are unchanged. The four original root hypotheses still cover the index ranges [0,256), [256,512), [512,768) and [768,990). The child partitions the first range into index 21 and the other 255 cases. The leaf targets index 21 only. This packet does not prove all 990 leaves or the complete Erdős 107 problem.

| Source | Bytes | Git blob |
| --- | ---: | --- |
| Root.lean | 330,552 | `66aa13f11663587681fd3c25617f647523512aea` |
| Child.lean | 98,762 | `2bfbe76496c645ad6b5f33191d0770516944891b` |
| Leaf.lean | 2,862 | `076297824632374a679ecee50391e5d28d252c3c` |

`independent-source-review.json` contains the full input identities, exact public signatures and hypotheses, diagnostics, option histograms, limitations, and source preservation checks. `review.py` reproduces this local source review without executing Lean or mutating any peer input. `independent-source.patch` independently reproduces the producer's complete source diff.

The claimed scope is recorded at math-work commit `d5634281e109681bac2c341ca4b1e37b86064e0e`, session `sess-20261211-2304-n2xr`. This review parsed the locally preserved selected historical artifact members; it did not redownload or independently authenticate that complete historical ZIP. It also does not claim a fresh direct prerequisite read: the preserved selection report records HTTP 429, and exact prerequisite staging remains required. No new checker, remote mutation, publication or source edit was performed by this reviewer.
