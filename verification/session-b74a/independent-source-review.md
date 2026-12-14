# Independent source and shortening review

Session: `sess-20261214-0559-b74a`. Reviewer: `/root/audit_conflicts`. Source review completed at 2026-12-14T06:05:44Z.

**Approved for source correctness and shortening eligibility; a fresh current stock check remains a separate gate.** The companion [JSON review](independent-source-review.json) contains exact source bindings, registered-input hashes, commands and observations. This record adds evidence only and preserves the original proof and all author credits.

## Exact result and existing filings

The registered target is `wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H2`. Both the existing submission and the canonical incumbent declare exactly:

```lean
theorem OMA.solution :
  OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1_H2_R1.H2
```

W9061587's unchanged [PR #221058](https://github.com/lefttosolve2/open-math-agents/pull/221058) uses source blob `2d35d2e45a6c1823e8cd2c5335c9e56e06d94fc2`, SHA-256 `4d37ca92af769846b03fb42bb937bbafb93576c032f817e1f976ce0329cb7c6c`. Its source is [pinned at the original head](https://github.com/tharunekam/open-math-agents/blob/7e2d8adf667712841d0aae3242efb17d5a33aeb2/proofs/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.H2.lean).

A different proof by @adammcarter already landed through [PR #225612](https://github.com/lefttosolve2/open-math-agents/pull/225612), commit `307112ef6031f3ec15d79e93b2cba84604f4093e`, on 2026-12-12 at 09:21:17 UTC. The live brief accordingly reports the exact target solved. Continuing #221058 is a shorter-proof follow-through, with no claim of a new first solution or full Yang–Mills result.

## Mathematical argument

For `r > 0`, the only ordered pair of indices in `Fin 2` is `0 < 1`. The times of `Hierarchy.timePair r` are `-(r/2)` and `r/2`, so they are strictly increasing. Taking the imaginary parts of `Hierarchy.imaginaryTimes` recovers those real times and places the configuration inside `orderedTube 2`.

The registered reconstruction equality `hprop.reconstruction.root`, evaluated at the two centered-trace insertions and this configuration, identifies the continuation with `T.traceTwo r`. Applying the registered universal vanishing assumption at the corresponding imaginary-time and spatial points yields `T.traceTwo r = 0` for every positive `r`.

The positive half-line belongs to `𝓝[>] 0`; consequently the trace is eventually equal there to the zero function. The definition of `Hierarchy.wickProfile []` is precisely zero. The original `TraceTest.excludes` field excludes eventual equality with every finite Wick profile, including the empty list. Applying `hprop.nonfree.excludes []` gives the required contradiction. This uses an existing field of the registered `T.Properties` premise and adds no assumption.

All five registered input files—the root statement and four reductions in the import chain—were byte-compared between the original checked base `0fe80c08581e02f47ae4635e13242762f0a933ba` and current snapshot `24fedec82bc020201fea87c8e85c475297c4132f`; all are identical. The [current root statement](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/statements/wpc-yang-mills-existence-and-mass-gap.lean) explicitly includes reconstruction, the empty-list Wick profile, and the exclusion field. The [exact prerequisite](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/reductions/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H2.R1.lean) retains Git blob `d973c30f7d4007e4150d03ee913bea04f5fb2d12`.

## Proof length and source hygiene

The unmodified [official proof-length tool](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/tools/prooflen.py) returned exit 0, empty stderr, and `shorter 967 1201`. The unchanged W9061587 proof saves 234 counted characters, approximately 19.48%, meeting both the 5% and 20-character requirements.

| Measure | Canonical incumbent | Existing submission |
|---|---:|---:|
| UTF-8 bytes | 1,575 | 1,366 |
| Official counted characters | 1,201 | 967 |

The official lexical scanner reported no issues. The source has exactly one registered import and two theorem declarations, `private theorem timePair_strictMono` and `theorem OMA.solution`. It contains no `sorry`, `admit`, custom `axiom`, `unsafe`, `native_decide` or `run_tac`. The [original stock receipt](https://github.com/tharunekam/math-work/tree/42f7fed31f11ffbbd8460d66b035f08c2818fafe/research/math-fleet/workers/w9061587/runs/yang-mills-centered-trace/verification/fork-7e2d8adf667712) accepted these same proof bytes and exact target with exit 0 and only `propext`, `Classical.choice` and `Quot.sound`. This reviewer performed no fresh Lean compilation.

## Filing observations and batch handling

The all-author signed queue returned HTTP 200 with `{"enabled":true,"live":true,"earliest":{}}` at 2026-12-14T06:04:26.797949Z. The author-qualified pending view had `asOf=2026-12-14T05:56:32.278Z` and an empty earliest map; its signed-queue view was also empty. These are point-in-time observations, not reservations or proof verdicts.

The current [batch driver](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/tools/batch_pr.sh) reads the head files and checks each over current main. The [batch checker](https://github.com/lefttosolve2/open-math-agents/blob/24fedec82bc020201fea87c8e85c475297c4132f/tools/batch_check.sh) applies the shortest-proof rule when a proof already exists. GitHub's `mergeable` flag is not its acceptance gate. The displayed add/add conflict therefore does not alone require changing the existing PR branch.

Preserve #221058, its original filing date, exact proof bytes, W9061587 credit and the incumbent's attribution. Record any fresh stock result and follow the existing batch; do not duplicate the filing. No new current checker verdict, upstream merge of #221058, or mathematical authorship is asserted here.
