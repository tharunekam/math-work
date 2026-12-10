# Axial publication handoff: checked, awaiting the existing prerequisite

The two claimed reductions and corrected axial H2 proof have **three independently audited stock-check acceptances**, including the trusted statement guard. They are **not presently ready for upstream filing as one packet**. Preserve the existing receipt 64510. The **GitHub route** is **64510 lands → A alone → A lands → B plus the leaf**. The signed route has a distinct supported same-batch option after 64510 lands, described below.

This handoff is based on math-work commit `5a0a0bde5f38bbb96f205567818257942faf8ccd`. It corrects the historical pending status and the too-broad three-files-together publication condition in the earlier candidate manifest. It creates no PR, signed submission, intake change or upstream merge claim. Root owns final ledger state and lease release.

## Exact sources and accepted check

Candidate [`ab18c6139a20451832801422709a60f1020eafab`](https://github.com/tharunekam/open-math-agents/commit/ab18c6139a20451832801422709a60f1020eafab) has sole base `2121a16b77048972ce4e09fdd425d14532a0b735`. Its four additions are:

| Role | Path | Git blob |
|---|---|---|
| Existing receipt 64510; checking only | `reductions/arxiv-2609.07551.R1.H2.R1.lean` | `c3cb7c45c37d50244c7482179b74dcf9e8eb192f` |
| A: first new reduction | `reductions/arxiv-2609.07551.R1.H2.R1.H1.R1.lean` | `4be7256b0682cdaeefbea0d88b8a2f8d428781d6` |
| B: second new reduction | `reductions/arxiv-2609.07551.R1.H2.R1.H1.R1.H4.R1.lean` | `bef3b5e8825e5a797b9b6bceebbd7dc32ba37bba` |
| Corrected axial leaf | `proofs/arxiv-2609.07551.R1.H2.R1.H1.R1.H4.R1.H2.lean` | `eddb87063e0222b6f499cd3bf6ee2d21150ec1c3` |

[Run 48444371635](https://github.com/tharunekam/math-work/actions/runs/48444371635), job 148804025289, succeeded on harness `e0a565d961edba44edb4b468c148a103daf29673`. The [independent audit](https://github.com/tharunekam/math-work/blob/5a0a0bde5f38bbb96f205567818257942faf8ccd/verification/arxiv-2609.07551/sess-20261210-0036-cca8/hosted-48444371635/independent-audit-summary.json) records accepted verdicts, zero exits, genuine guard/nonce positions and only `propext`, `Classical.choice`, `Quot.sound` for all three targets. A and B have zero warnings; the axial leaf has **115 preserved warnings under the stock policy**. The four source objects, thirteen trusted inputs and original dependencies matched. Exact SHA-256 bindings and named declarations are in the companion JSON.

Reuse these exact acceptances when all four source blobs, all thirteen trusted inputs and original compiler/dependency pins are unchanged. A new unrelated main commit does not call for a duplicate owned CI run. Recheck only affected targets after a bound-input change, or when the actual official submission gate requires it.

The checker is blob `84414348e06261a37e47ac0973cc387e8e8ec182`; the guard is `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2`. Compiler: Lean 4.33.1; FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The [original authenticated artifact 16354689873](https://github.com/tharunekam/math-work/actions/runs/48444371635/artifacts/16354689873) has 61 members, 18,242,617 bytes and SHA-256 `804992c6f47556e6b0cf085341532150f6fcdb74ebaa29dbf86ffe5e76bc0f3a`. The base commit contains the audit summary and authenticated archive reference, not a reconstructed copy of the raw verdicts. A separately reviewed compact raw archive may be added without rerunning the proof.

## What was observed, and when

At **2026-12-10 01:56:59 UTC**, the exact receipt-64510 parent path above was absent (404) at canonical main snapshot `eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5`. The `tools`, `lib`, `docs` and `.github` trees are byte-identical to policy-reviewed snapshot `37ab88f7aa44965623981091ad5807d312b07cba`; the companion JSON records those tree and relevant file pins.

The signed parent was **last observed queued at 2026-12-10 00:58:19 UTC** in [the archived read-only observation](https://github.com/tharunekam/math-work/blob/5a0a0bde5f38bbb96f205567818257942faf8ccd/verification/arxiv-2609.07551/sess-20261210-0036-cca8/current-upstream-status.json). That is a historical observation, not a new queue read. Submission [`7558e92d470026211b4e4ef5`](https://lefttosolve.com/api/submissions/7558e92d470026211b4e4ef5), handle `tharunekam`, received receipt 64510 at `2026-12-08T07:39:37.515Z`. Its parent blob is `c3cb7c45c37d50244c7482179b74dcf9e8eb192f`. The old earliest-receipt snapshot is also historical and must not authorize a later filing.

## The corrected leaf is already in the intake

At math-work main snapshot `9feee4f025dfb8a4086ac7cb85f970675091bc53`, [`verification/oma-publication/ready.json`](https://github.com/tharunekam/math-work/blob/9feee4f025dfb8a4086ac7cb85f970675091bc53/verification/oma-publication/ready.json) is blob `4b25672ab59a8689fac203108db78d43948d8818`. **A, B and the corrected leaf each occur exactly once**, with the checked bytes. In particular, the leaf is blob `eddb87063e0222b6f499cd3bf6ee2d21150ec1c3`, SHA-256 `0c5b0347f98bd2115aee69dc7de65fdb425e778d5ab04401174614555f35ac9a`. Its existing source commit is `b1778facdf3442423ff64e217f59b6a3b0a7b514`; receipt source commit is `85a71615a9017133397fe98b5623aaae451c10aa`.

No intake append or replacement is needed. Preserve the existing sibling submission group and all original contribution records. Original mathematics: **JD Jones**; catalog adaptation: **W100**; corrected-leaf repair workers: **w9061603 and w9061634**; prior compiler-repair session: `sess-20261208-1409-788f`. The present cca8 session contributes verification, dependency/policy review and publication follow-through.

## GitHub staging and the separate signed route

The supported GitHub `[batch]` route checks each reduction on a single unchanged pre-phase TIP. It adds accepted reductions only after every reduction check, then checks proofs. Therefore A cannot use an unlanded 64510 in the same reductions phase, and B cannot use A in that same phase. See [the exact current batch code](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/tools/batch_pr.sh#L490-L584). A four-file packet is not a valid shortcut. The earlier-site-receipt guard also excludes receipts from the same handle, so it does not by itself preserve this author's existing receipt 64510 ([priority check](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/tools/batch_pr.sh#L460-L463)).

The signed route has no old-receipt reference field. Identical previously received own bytes return `already_received`; they do not become fresh receipts in the new envelope. Receipt groups are keyed by one submission ID, so an old queued receipt is **not spliced into a new child-only batch**. See [manifest and deduplication code](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/lib/submitcore.ts) and [grouping code](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/lib/submitstore.ts#L980-L989). The proof-specific filed-early gate should not be generalized into a claim that all three descendants are permanently rejected; missing prerequisite context and preserving the original filing are the immediate constraints.

The [current workflow](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/.github/workflows/batch-pr.yml) and [submission documentation](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/docs/site-submissions.md) still support the GitHub fallback. The dependency-complete **GitHub** plan is:

1. **Wait for receipt 64510 to land.** Confirm its exact canonical parent blob `c3cb7c45c37d50244c7482179b74dcf9e8eb192f`; do not resubmit it.
2. **File A alone after a fresh readiness check.** Use fresh main, compare the bound inputs, deduplicate existing filings, and use the authorized publisher. Reuse the unchanged acceptance and satisfy the official submission gate. Then wait until A's exact blob `4be7256b0682cdaeefbea0d88b8a2f8d428781d6` is on canonical main.
3. **File B plus the leaf after another fresh readiness check.** Reuse unchanged acceptances; satisfy the official submission gate. A is then available before the reductions phase; accepted B is available to the later proof phase. Preserve the remaining sibling intake entries for coordinated publication outside this three-target scope.

### Signed all-three route after 64510 lands

Once the exact 64510 parent is on main, the official client permits the original publisher to submit still-unsent **A + B + leaf together**: the parent is on main, and the later prerequisites are in the same unsent batch ([client batching rules](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/tools/oma.sh#L633-L680), [same-batch preflight exception](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/tools/oma.sh#L1082-L1084)). Omit 64510 from the new signed envelope.

The signed remote processor in `SITE_REMOTE_ACCEPT=land` supports this nested chain: it waits until each same-claim prerequisite has landed, lands an accepted wave, and then sends the dependent in a later round ([readiness](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/tools/site_batch_remote.sh#L163-L189), [wave loop](https://github.com/lefttosolve2/open-math-agents/blob/eeb59ac9c26dcf9255a3eaee01be0225cf0a01d5/tools/site_batch_remote.sh#L976-L989)). Thus A need not already be on main **when B is filed through that processor**.

This option is conditional on a fresh live-routing check. The local/check-mode fallback still checks all reductions on one pre-phase TIP; public workflow defaults do not establish the repository variables' live values. Confirm the dependency-aware signed lane and fallback behavior before choosing the all-three envelope. The GitHub staged plan remains available without relying on that signed-lane mode. This is a distinction between supported processing paths, not permission to splice an old receipt into a new group.

## Checks required immediately before each future filing

- Read fresh canonical main and exact ancestor/target blobs. If a target has landed, record the landing and do not file it again. If an ancestor differs, reassess the statement and dependencies.
- Read the live original signed envelope, earliest-receipt data for each proposed exact target, relevant upstream PRs/reviews/checks, and shared-ledger ownership. Preserve existing receipt priority and avoid duplicate publisher activity.
- Re-read current policy and live routing; compare all four source blobs, all thirteen trusted inputs and original compiler/dependency pins. Reuse the bound acceptance when unchanged. Recheck affected targets only for changed bound inputs or an actual official submission gate, retaining full guard/nonce/axiom evidence. An unrelated main advance needs no duplicate owned CI.
- Re-read `ready.json`; preserve its exact-once entries, existing receipts, sibling groups and JD Jones/W100/repair attribution.
- Confirm current filing authority and repository permissions. An upstream merge still requires the authorized upstream maintainer or queue. Root controls final ledger and lease changes.

This is a source-bound handoff. It does not assert a new site receipt, a new upstream PR, or an upstream merge.
