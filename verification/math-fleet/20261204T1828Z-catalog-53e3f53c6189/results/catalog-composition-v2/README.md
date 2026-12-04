# Preserved composition v2 parser failure

[Run 47423424763](https://github.com/tharunekam/math-work/actions/runs/47423424763), job 145357612681, checked commit 0abae5c0e919acb64f3946cdce8134ca482939f7. All 35 prerequisite modules compiled and their 224 reports passed. The final CornerCatalogCompositionReview module failed in 2.803 seconds because its local case-split identifier used the reserved Lean token `prefix`; three subsequent parser/goal errors were consequences. No cgroup OOM event or timeout occurred.

The exact receipt and whole artifact passed independent integrity verification, while the whole-request acceptance gates correctly failed. No new theorem from the failed module is counted as accepted. The v3 repair changes only the two binder/reference occurrences to `hPrefix`; all theorem statements, all 35 prerequisite source records, and all resource limits are preserved. A pinned reserved-identifier audit is included in that new packet.

Raw receipt: 106,047 bytes, SHA-256 9453813478f1e1eaa56c0d9f905ccfdb9ef9aed56c78dace84e4d71ecfcfc0a6. Artifact: 73,985,439 bytes, SHA-256 b9eaa97a8f21e6e8292610b377cb27b5fc2f5a3804926e0687f8397c4de72332.

The physical-prefix and exact catalog-refutation obligations remain explicit. official_checked, full_root_accepted, and publication_ready remain false.
