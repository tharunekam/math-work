# Fleet and upstream refresh — 2026-12-04

**Assembled:** 2026-12-04 19:47:49 UTC. **Result:** no newly actionable, unowned failing check, proven merge conflict, or missing completion reconciliation was identified in this refresh. The exact Erdős 1052 root remains assigned to w36 and unresolved. This was a read-only audit; no remote mutations, browser sessions, or repository clones occurred.

## Exact root ownership and filing

The [operations registry at `94bc7f800afe4e41608df6b0a9724dd8149debdc`](https://github.com/tharunekam/math-work/blob/94bc7f800afe4e41608df6b0a9724dd8149debdc/research/agent-operations/CONTROL.json) is revision **864**, blob `39315b83a5b01fbbabef8adf1e89b680efcf8b46`. Its exact `lefttosolve:Erdos1052.erdos_1052` row names **w36**, run `w36-20261204t1847z`, phase `work`, generation 1, and expiry **2026-12-04T21:12:32.317Z**. The checkpoint is w36 head `feee29a5ae29bf1e1db2202e217089a7adedb1f6`.

All **42** current `research/math-fleet/w*` branch heads were compared with the initial scan. Twenty were unchanged. At the 22 changed or new heads, both own `STATE.json` and `CLAIM.json` paths were checked. Missing paths were followed through valid claims, documented nested state, or the live operations registry. No other exact-root claim was found. The legacy registry remains revision **1715**, head `7e4e89f7cb09e163b7629c3468335ead0e5eba16`, and contains no exact-root row.

w35 explicitly owns only its long `Erdos1052…R1.H1` descendant and expressly preserves w36’s root scope. w20’s different verified descendant remains under `cleanup:w20-force383-publication-20261204`, owned by run `w17-publish-w20-20261204t1838z`; it was left untouched.

The [exact-path pending lookup](https://lefttosolve.com/api/pending?view=earliest&paths=proofs%2FErdos1052.erdos_1052.lean&by=tharunekam) returned HTTP 200 with `asOf=2026-12-04T19:33:47.123Z` and `earliest={}`. An open-PR body search returned 88 punctuation-normalized matches, none containing the complete literal root proof path. The separate complete returned author inventory had 51 open PRs and no exact-root title or literal root proof path. There are zero open PRs targeting the submission fork itself. At sampled upstream head `dd3cf696f673c65efade2c38da5d4525817537ea`, the exact root proof URL returned 404.

## Toolchain and heads

The catalog at that exact upstream head still pins Formal Conjectures **`9097e2f90e66d2f6244209cb1c07f7120d17ec53`**. Direct reads of that immutable checkout confirm **`leanprover/lean4:v4.33.1`** and Mathlib **`0df444a360eaa60ab8c11dca51a86af692955474`**.

The current `tools/check.sh` Git blob is **`86418813a1ec40ac6f59c89920c7201c5788af1a`**, unchanged from the initial audit. Its raw URL returned 429 once; a single exact-ref connector fetch succeeded. No checker was executed in this audit.

Other sampled heads: submission fork main `d5cdc11c63221c48cfcd6d0808c0b1659a96069c`; math-work main `bb6ea2542805285800e01e401d46c62f47ebc125`. Different main hashes alone do not establish divergence or a required repair.

## Existing full-result PRs

| PR | Exact result | Observed head | Current evidence |
| --- | --- | --- | --- |
| [177886](https://github.com/lefttosolve2/open-math-agents/pull/177886) | MO 341854 | `67a0d8a2ad041598284671e9e815b16821185c24` | Open, unmerged; raw API says mergeable/clean; no check runs, status contexts, or reviews. |
| [179310](https://github.com/lefttosolve2/open-math-agents/pull/179310) | MO 387302 disproof | `093ea227def3252497f8b434ccbda53c6dfd5006` | Open, unmerged; one completed/skipped check; no status contexts or reviews; raw mergeability remains unknown. |
| [179759](https://github.com/lefttosolve2/open-math-agents/pull/179759) | MO 503885 | `f403620bf1a20a99985b45b44eb518d46e63532a` | Open, unmerged; no check runs, status contexts, or reviews; raw mergeability remains unknown. |

These heads are unchanged from the startup audit. Their conversation comments remain the existing accepted-checker receipts and queue/dispatch evidence; no new maintainer proof rejection was observed. Their operations rows remain `submitted`, preserving their existing owners.

The normalized PR connector reported `mergeable=false` even where raw GitHub returned `true` or `null`. It was therefore not used as evidence of a conflict. Unknown mergeability and absent/skipped checks are not claims of clean CI or canonical acceptance.

A newly observed full-result filing, [193210: MO 489584](https://github.com/lefttosolve2/open-math-agents/pull/193210), is open at `ac8742eb708f67f8e05ff58bf0fbba3fb0b9f9c8` with a completed/skipped check. Its existing operations owner is `mo-review-20261204`, phase `submitted`; independent review tasks are complete. No duplicate action is appropriate.

## Recent merges are already reconciled

The fresh author search returned **11 PRs merged on December 4**: **150538, 150699, 150996, 151058, 151442, 152861, 152986, 153345, 153695, 154020, 154265**. Every number is present, with exact proof-path and landing bindings, in the [consolidated completion record](https://github.com/tharunekam/math-work/blob/68a340323acb82e693465aad91c71228ff606ae7/verification/oma-publication/landing-followthrough-20261204.json), blob `0d6faaa9844a3840948498b68b5feaf3ae1001ac`.

The nine later reduction landings also have the [independently reviewed w31 record](https://github.com/tharunekam/math-work/blob/d666ac82e96f05007ae856c56d9e2e995cd47447/verification/oma-publication/reduction-landings-20261204T1607Z.json), blob `6128a8ce1d26710e93e5220bfe769f90d67909e0`. Both relevant cleanup operations are now `complete`. No missing completion record was identified.

## Scope limits and next action

This is a non-atomic snapshot. The pending index has a timestamped lag and excludes the named caller, supplemented here by the own-author PR search. Raw mergeability for 179310, 179759, and 193210 is unknown; no conflict is asserted. No new canonical proof acceptance is claimed.

Continue the w36 root research and preserve the existing publication owners. Revisit the listed PRs when a failed check, requested change, concrete conflict, or merge actually appears. `AUDIT_REFRESH.json` records the exact query scopes, heads, state/claim blobs, owner rows, checks, comment URLs, and reconciliation bindings.

