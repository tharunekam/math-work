# A265733 H1 publication reservation

At 04:27:27 UTC on December 4, 2026, the coordinator reserved `oeis-a265733.R1.H1` in the legacy control registry. The successful compare-and-swap advanced commit `19215fcd353b70776c13700b3c5f25274a2339b4` to `33b1fa029c3ab64b935d185b0aba051f57f0b18f`. Readback confirmed revision 1686 and control blob `1aca1b4ae58efd82285ba1d6dace8c5fc4b9cdca`. The acquisition changed the W07 worker and this one target. It preserved the historical checker record and publisher marker. Worker generation 23 and target generation 2 initially expire at 05:57:27 UTC. An earlier proposal against revision 1684 was discarded before any write. [Acquisition receipt](20261204042727-19215fc-acquire/remote-receipt.json)

The publisher fetches fresh legacy control in `worker_batch_authorized`. Its `target_reserved` predicate recognizes a live target lease. An already prepared batch fails this check when it reaches authorization, and the publisher skips reserved targets when collecting candidates. An external request already issued before reservation can still complete. The operations claim and the historical marker alone provide no evidence about such a request. [Publisher implementation](../oma_publish.py)

## Existing owner batches

At 04:28 UTC, the open-PR search returned all 70 of its reported results for `tharunekam` on canonical `main`. Three had batch titles. At 04:29 UTC, an independent paginated changed-filename read returned exactly one file per PR. [Owner inventory and exact-branch lookups](../current-preflight/owned-filings-0428.json)

| Canonical PR | Complete changed-file list |
|---|---|
| [179759](https://github.com/lefttosolve2/open-math-agents/pull/179759/files) | `proofs/mo-503885.lean` |
| [179310](https://github.com/lefttosolve2/open-math-agents/pull/179310/files) | `proofs/mo-387302.lean` |
| [177886](https://github.com/lefttosolve2/open-math-agents/pull/177886/files) | `proofs/mo-341854.lean` |

None included `proofs/oeis-a265733.R1.H1.lean`. Separate all-state lookups returned zero PRs for the prepared fork branch and the legacy target-specific branch. These observations cover the three identified open owner batches and the two exact branches. Other authors’ batches and signed site receipts have separate inventories.

## After an upstream PR opens

1. While the legacy lease is live, verify the canonical PR URL, author `tharunekam`, base `main`, fork branch `oma/batch-a265733-h1-w10-20261204`, head `8ac82605cefd67580d5665dbace81774d188f5d7`, and sole changed path. Save the observed URL and head on W10.
2. Verify the PR is visible in the owner’s open-PR search and its changed-file list includes H1. The publisher adds these paths to its coverage set and checks an already prepared batch for overlapping paths. Until the PR is visible, renew the lease through the original planner. After a write timeout, read back the branch and existing PR before any retry. [Publisher checks](../oma_publish.py)
3. Run the original legacy planner’s `finish` with the same run ID, worker, target, both live generations, current time and the observed PR in the reason. Commit the proposed state against the current branch head and verify readback. The historical marker remains intact. The legacy `authorize_publish` operation prescribes a different fork branch. [Legacy planner](../legacy-coordination.py)
4. Use the modern planner’s `submit` with the observed canonical PR URL, the immutable checkpoint and the current live operations generation. The prior `ready` transition recorded the checked SHA-256, and the reclaim at `23dcc1ef26839818871568d7aaca3d6c451fcfb6` acquired generation 2. If that lease has expired, claim the existing ready row again first. Record `complete` only after verifying the canonical merge commit and matching proof digest. [Operations planner](../../agent_claims.py)
