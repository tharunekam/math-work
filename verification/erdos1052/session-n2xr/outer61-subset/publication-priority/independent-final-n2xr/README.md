# Outer61 final bounded publication-priority evidence

**PASS_NO_OBSERVED_EXACT_CONFLICT_WITHIN_BOUNDED_COVERAGE.** This is a frozen read-only observation, not a lock or a complete historical all-author absence proof.

At the observed canonical commit `54b88cba3cae8ec657b680a036f6e864cd9cc16f`, the exact Outer61 proof path returned 404. The full registered prerequisite rehashes to blob `a85f570615805b4f734d39b1c2969d3d8f81d114`. Tools tree `83f9c965455be41ed173b8ee5ab2ce9eae341a31`, data tree `5830d85bc1e58a2bf0ed553f725d1fe3efd1589d`, catalog blob `9c9b1d20803851094031450fef9edfa7c1ff393a`, and all five critical checker blobs match the accepted replay base.

The exact submission fork ref still points to accepted commit `5dd8a0aba524b192d578bdd835a4765744977a53`, tree `05ca1320b99e68e147e58d29acb07ae4dd801ed0`, with sole parent `3a940323db2da627117089ffd0895be86517d379`. All-state exact-head PR lookups on both upstream and the submission fork were empty at their recorded times.

The live exact-path signed queue was empty. Both pending views were empty with cached `asOf` **2026-12-12T03:46:58.896Z**, about 264 seconds old when read at 03:51:23 UTC. That cache age is retained explicitly.

## Fixed PR refresh

The review read six updated-descending open-PR roster pages, each with 100 rows. The oldest observed update was 03:09:07 UTC, crossing the prior scan's 03:10:09.743 UTC start cutoff. Deduplication selected 576 updated PRs. Adding 84 prior-only PRs produced a fixed union of **660 PRs** and reobserved all 88 PRs from the previous 115-filename scan.

All 660 complete paginated filename inventories passed head, base and file-count checks before and after reading. They contain **997 filename entries**, with **zero exact target matches** and **zero unresolved exceptions**. All were open at their final observations. The fixed filename audit ran from **03:53:55.835Z to 03:54:53.296Z**. It was not extended to chase subsequent roster movement.

The six roster pages and per-PR reads are not an atomic snapshot. Older untouched PRs outside the observed caches and later creations/updates remain outside coverage. The pinned canonical absence likewise says nothing about future commits to a moving main ref.

## Evidence and archival format

`final-findings.json` contains the exact timestamps, canonical/fork identities, queue ages, counts and limitations. `publication-body-review.json` verifies the finite statement, preserved source attribution and actual accepted receipt facts in the final PR text. `pr-refresh-summary.json` preserves the selected cohort and result counts.

`raw-evidence.zip` stores all 17 original raw observation files, including complete roster bodies and every PR filename list. It is deterministic: sorted member names, fixed 1980-01-01 timestamps, regular-file modes and DEFLATE level 9. `raw-evidence-index.json` records every member's length, SHA256 and Git blob. Each decompressed member was verified against the exact original local bytes; the originals remain intact. This avoids redundant text uploads of more than 14 MB.

`refresh-native.py` documents the original read-only public API queries. `freeze-priority.py` validates and freezes existing local observations without making network requests. `SHA256SUMS.json` indexes the durable checkpoint files in this directory. No proof, workflow, queue entry, upstream PR, fork ref or shared claim was mutated by this reviewer. The separate authorized isolated evidence checkpoint contains only owned evidence additions.
