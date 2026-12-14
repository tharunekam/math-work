# Retire the superseded Yang–Mills trace submission

Session: `sess-20261214-0600-9a73`  
Cleanup task: `cleanup:pr221058-canonical-overlap`  
Recorded: 2026-12-14T06:10:24Z

## Exact result

The registered step `wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H2` is already present on canonical main through [PR #225612](https://github.com/lefttosolve2/open-math-agents/pull/225612) by **adammcarter**, merged 2026-12-12T09:21:17Z at `307112ef6031f3ec15d79e93b2cba84604f4093e`. Both source files declare exactly:

```lean
theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H2
```

[PR #221058](https://github.com/lefttosolve2/open-math-agents/pull/221058) by **tharunekam** remains open at the unchanged original head `7e2d8adf667712841d0aae3242efb17d5a33aeb2`. This cleanup marks that submission **SUPERSEDED**, not merged. Its original proof, authorship, body and historical accepted stock checker receipt are preserved. The original registration credit to @fomamarkov-creator and hierarchy definitions credit to @justusklocke-cloud are retained in the unchanged original PR body.

## Source binding

| Source | Git blob | SHA-256 | UTF-8 bytes |
| --- | --- | --- | ---: |
| Original PR #221058 | `2d35d2e45a6c1823e8cd2c5335c9e56e06d94fc2` | `4d37ca92af769846b03fb42bb937bbafb93576c032f817e1f976ce0329cb7c6c` | 1366 |
| Canonical proof | `4f546ddd81d7fde0defb2d37234e38937df1816f` | `87e0f12a2a8cdc653b38e1ec22bb4088a4381c3efac0f9111d0a399d5f5cc0d4` | 1575 |

The canonical snapshot is `c73ac2880df97f53198524ada47b44565d33a98e`. Independent review also read the proof at the competing merge commit and confirmed identical bytes. The canonical prerequisite reduction remains blob `d973c30f7d4007e4150d03ee913bea04f5fb2d12`.

## Ownership and review

The cleanup claim was committed as `9cb261d539877bd42224853f1cda5c25313a9a04` in the live operations registry, generation 1, run `sess-20261214-0600-9a73-pr221058`. Both registries were checked; there is no live exact-target claim or publication intent. The related root lease expired on December 7. The original worker branch has not advanced since December 7, and the PR has no comments, review submissions, or inline review threads indicating active repair.

An independent reviewer confirmed the identical target, canonical landing, unchanged original head and absence of visible repair intent. This is a source and metadata check, not a new Lean compilation. No Lean source is changed by this cleanup.

## Files and disposition

`evidence.json` binds the primary observations, `independent-review.json` records the independent review, and `ownership.json` records the exact registry snapshots and claim. Both original source texts and the previous worker state are archived. The existing worker STATE is marked SUPERSEDED, preserving its original run ID and proof/receipt identifiers. `closure-result.json` records the attempted close, actual access failure, and unchanged open PR read-back. The old December 9 fleet audit snapshot remains historical and unchanged.

## Closure outcome and restart condition

The GitHub integration rejected the requested PR update with HTTP 403 (`Resource not accessible by integration`). The authorized local browser is unavailable in this chat's originating context. Local `gh` has no logged-in GitHub hosts. Consequently **PR #221058 remains open and unmerged**; its body and head are unchanged. No closure is claimed.

The exact, reviewable replacement body and `state: closed` request are saved in `prepared-pr-update.json`. A session with the authorized GitHub user connection or connected Brave browser can recheck the current target, PR head and ownership, apply that request, and record the read-back result. This cleanup claim is released as blocked on access. The canonical-target SUPERSEDED status and immutable proof evidence remain valid.
