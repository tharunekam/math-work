# Kernel runtime and publication route

Recorded 2026-12-04T20:31:36Z.

The immutable H2, H3, and H4 complete candidate sources are being checked in runs 47415147622, 47416268576, and 47416566299. Source review and independent replay have passed; a fresh official accepted verdict has not yet been observed. Do not mark these candidates official_checked or file them as checked proofs until the raw verdict and allowed-axiom audit match their exact hashes.

The archived 55 individual leaf proofs were accepted. Their separate official checks total 3,184 s for H2, 7,203 s for H3 and 26,423 s for H4. These measurements are for different individual files, include repeated common elaboration and checker setup, and are not measurements of the current combined files. The exact receipts and source matching are retained in historical-leaf-timing.json. The pinned canonical checker has an unchanged 1,800-second Lean limit, so aggregate kernel time is a concrete risk.

A separate clean three-reduction branch, 8480326bc1a4d64b94f1c6b5c0dfcdaabbbdb4d8, contains exactly the original accepted reductions 11232, 11236, and 11249 on canonical 7d709da61b9f54d236127fe217cfd46d6ebdb04f. A fresh per-file official check is requested by this checkpoint. This preserves the dependency route if the direct aggregate route exceeds the official limit; the reductions alone do not complete the three cases.

Optimization work is isolated from all launched immutable sources. Current profiling attributes 1,448,093 row selections to H2, with only 19,489 hint-interval scans. Candidate changes must retain the exact target and ordinary Lean kernel trust, receive source/equivalence review, and pass a new official check. Raw failed or timed-out receipts will be preserved rather than silently rerunning identical bytes.
