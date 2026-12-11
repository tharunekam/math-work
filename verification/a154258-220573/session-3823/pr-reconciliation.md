# PR reconciliation evidence

Session `sess-20261211-2010-3823`. Live reads were made on December 11, 2026 between 20:11:11 and 20:15:28 UTC.

## Required tracking correction

[PR #220573](https://github.com/lefttosolve2/open-math-agents/pull/220573) is closed and unmerged. Its [timeline](https://api.github.com/repos/lefttosolve2/open-math-agents/issues/220573/timeline?per_page=100) records account `tharunekam` closing it at **2026-12-10 04:08:05 UTC**, then deleting its head branch two seconds later. The final head is `c2c39a1985391f8a7cec0d171f45335efc4c9e0a`.

The complete returned timeline contains 13 events and no retirement comment or review. The closure has no explicit state reason. The account identity alone does not establish which human or session performed the action.

The [shared ledger at ebe1ee3](https://github.com/tharunekam/math-work/blob/ebe1ee308d564afcf745cab6e6b286da3cc78dec/SWARM_STATE.md) ends with the earlier 03:10 UTC submission and release. It still describes the PR as open. Reconcile that historical statement to the actual closure, retain the proof evidence and credits, and leave the retired branch untouched.

At canonical main `7d66790a78e7db6dd92b8adbba24a3597355e20b`, the BSD proof remains the incumbent `063e48924a3f241d5891c1a92fdded2b2efef077`. The candidate shortening remains available by immutable commit with blob `986a25b34bac686eb721ba8d58cfa74c86b5d770`. The candidate A154 reduction is `477cf6600da046c1543d55c1a7f18badc7afef40`, while that reduction path is absent from canonical main. No replacement of this H2 target appeared in the fresh PR search. Two other matches concern its sibling H1.

## E138 remains pending

[PR #222000](https://github.com/lefttosolve2/open-math-agents/pull/222000) is open and unmerged. PR metadata, the fork branch and the upstream pull ref all resolve to `e1d07d7c8ffe9bb4af9bde4b8741b6494f08f34e`.

The [comparison with the pinned current main](https://github.com/lefttosolve2/open-math-agents/compare/7d66790a78e7db6dd92b8adbba24a3597355e20b...e1d07d7c8ffe9bb4af9bde4b8741b6494f08f34e) contains exactly four additions.

| Kind | Target suffix |
| --- | --- |
| Reduction | `Erdos138.erdos_138.variants.upper.R2.H2.R1` |
| Proof | `R1.H1` |
| Proof | `R1.H3` |
| Proof | `R1.H4` |

All four complete paths are recorded in the JSON and remain absent from that canonical snapshot. The merge base is `b74143422fa42e4d8a016f838eea4a3f962b564c`, with seven commits ahead and 45,551 behind.

Raw PR metadata still names base `50a509af8e49912273a61ac9d15b9d0f143bc2e4` and reports 2,525 changed files. Raw mergeability is null with state unknown, although the normalized connector reports true. Preserve this discrepancy. The current exact comparison and matching heads provide no reason for another branch refresh.

The current check is completed and skipped, consistent with the trusted check-proof workflow excluding batch titles. There are no issue comments or review comments.

## Remaining fleet findings

Fresh listings contain 30 open upstream PRs and zero open fork PRs. No merged author PR was found after December 10 at 03:00 UTC, and no open failed-status PR or changes-requested review was returned.

Four current heads have a `startup_failure` record with path `BuildFailed`. Each has zero jobs and a separate skipped ordinary check. Two heads have no check-runs. These observations establish no actual Lean failure to repair. The only open PR with issue comments is [#179310](https://github.com/lefttosolve2/open-math-agents/pull/179310), whose comments contain historical verification evidence and a maintainer dispatch request.

No concrete unowned open PR source repair was identified. Upstream batch acceptance and site credit require separate verification. The JSON lists every source snapshot and its SHA-256 and Git blob hash. The raw timeline and API snapshots accompany it.
