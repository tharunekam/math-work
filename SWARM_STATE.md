# Yang–Mills centered trace: existing PR repair

Session: `sess-20261214-0559-b74a`.
Problem: [wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H2](https://lefttosolve.com/p/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H2).
Existing upstream PR: [#221058](https://github.com/lefttosolve2/open-math-agents/pull/221058).
Status: IN_PROGRESS — narrow Phase 1 repair and current verification of an existing proof.
Observed canonical base: `24fedec82bc020201fea87c8e85c475297c4132f`.

## Atomic ownership

| Work item | State | Deliverable |
| --- | --- | --- |
| `verify_existing_shortening_b74a` | CLAIMED(sess-20261214-0559-b74a, 2026-12-14T06:04:03Z) | Verify W9061587's unchanged 1366-byte proof against the exact current upstream statement/toolchain and current shortening rule; archive command, source hashes, raw verdict, axiom report and independent review. |
| `repair_existing_pr_221058_b74a` | CLAIMED(sess-20261214-0559-b74a, 2026-12-14T06:04:03Z) | Reconcile current filing priority and remove the source conflict from the existing PR with a nonforced update only after acceptance; preserve original PR filing/authorship and report its actual disposition. |

Owned paths: `verification/session-b74a/` and this ledger only. Mathematical source remains W9061587's original proof. No ownership of the Yang–Mills root or other workers' lemmas is taken.

## Observed facts and plan

The original fork head is `7e2d8adf667712841d0aae3242efb17d5a33aeb2` on `research/yang-mills-ordered-trace-w9061587`. Its proof path is `proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H2.lean`, Git blob `2d35d2e45a6c1823e8cd2c5335c9e56e06d94fc2`, SHA-256 `4d37ca92af769846b03fb42bb937bbafb93576c032f817e1f976ce0329cb7c6c`.

The same exact target landed separately in @adammcarter's PR #225612 at `307112ef6031f3ec15d79e93b2cba84604f4093e`. Current incumbent blob is `4f546ddd81d7fde0defb2d37234e38937df1816f`. This creates an add/add conflict in the existing PR. Current official `tools/prooflen.py` reports `shorter 967 1201`: the original fleet source is an eligible shortening, not a new unsolved target.

The batch checker can evaluate the existing file even when GitHub shows a merge conflict; no skipped workflow is labelled a Lean failure. Verification and any branch refresh will preserve the exact theorem statement, original source and filing date. Do not open a duplicate PR. No current checker acceptance, canonical replacement or leaderboard credit is claimed by this ownership record.

The latest operations snapshot (revision 6865), legacy registry, existing PR metadata/comments and branch inventory contain no competing exact repair claim. The broader Yang–Mills root task remains unchanged.

Remaining source placeholders: 0 in the original submitted proof. Current exact upstream re-verification: PENDING. No new proof obligation has been claimed.
