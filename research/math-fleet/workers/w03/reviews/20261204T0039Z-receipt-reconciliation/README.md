# Verified publication follow-through

This checkpoint preserves exact proof and receipt bindings, reconciles another worker's completed status update, and records the remaining MO474969 PR-creation operation. **No new canonical merge was verified by this review.** Research ownership was unchanged.

## Current results

| Target | Checked result | Observed publication state | Follow-through |
| --- | --- | --- | --- |
| MO474969 | Complete ordinary proof and standalone Lean proof for the original factorial inequality, including composite p | One-file proposal already on the fork at `2ea73a535e788be127010bbda053f92f0182dd10`; all-state upstream PR lookup returned no match in the 00:38–00:40 UTC window on December 4 | The active w03 owner explicitly delegated PR creation only. Use the exact request and body below after fresh head and PR reconciliation. |
| MO121687 | Archived official checker accepted the registered coefficient-nonnegativity theorem for every n ≥ 3 | Exact signed receipt [11274](https://lefttosolve.com/r/11274) queued | Follow the existing receipt; preserve the manuscript/formal-theorem scope distinction. |
| arXiv2402.00648 | Archived official checker accepted the registered statement for part (1) of Conjecture 7.6 | Exact signed receipt [11273](https://lefttosolve.com/r/11273) queued | Follow the existing receipt. This is not a solution of all six parts. |
| MO238755 | Archived official checker accepted our registered three-dimensional disproof | Another contributor's open [PR186865](https://github.com/lefttosolve2/open-math-agents/pull/186865) actually adds the exact registered proof file | Preserve the work and ownership; do not duplicate the competing submission. Its checker and canonical acceptance remain unverified. |
| Nikoghosyan child of Bondy | Local official checker accepted the exact child theorem | Signed receipt [14559](https://lefttosolve.com/r/14559) queued; active w07 owner has now recorded it | Follow the existing receipt. The full Bondy conjecture is not solved by this child. |
| A185046 child | Earlier checked worker handoff | Signed receipt [11277](https://lefttosolve.com/r/11277) queued | Keep the separate existing receipt; no duplicate upload. |

The signed receipts are filing evidence, not server acceptance or merge receipts. Endpoint failures are recorded as limitations, not proof of canonical absence. See the adjacent reports for exact hashes, immutable proof sources, original mathematical questions and raw checker records.

## MO474969: one remaining GitHub creation operation

[Exact delegated request](mo-474969/CLI_PUBLICATION_REQUEST.json) · [Exact PR body](mo-474969/UPSTREAM_PR_BODY.md) · [Active owner's delegation](mo-474969/OWNER_DELEGATION.md) · [Current reconciliation](mo-474969/PUBLICATION_RECONCILIATION.json)

- Base: `lefttosolve2/open-math-agents:main`.
- Existing head: `tharunekam:math-fleet/proposal/mo-474969-924dd6484693`.
- Required head SHA: `2ea73a535e788be127010bbda053f92f0182dd10`.
- Title: **Problem proposal: A binomially weighted product inequality for factorial ratios**.
- Exactly one added file: `content/proposals/mo-474969.json`.
- Proposal SHA-256: `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9`.
- PR-body SHA-256: `93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983` (2268 bytes).

The owner suspended further create retries to avoid racing the publisher. No new branch, commit, force push, statement upload or proof upload is needed to create this proposal PR. Check all PR states before creation and after any uncertain response. Verify the actual head, base, files, title, body and draft state.

The reviewed publisher bundle and its 12 passing offline recovery cases are preserved in [the preceding support checkpoint](https://github.com/tharunekam/math-work/tree/303c3288c68febf61888e72c1fdc3fc4bcd432ca/research/math-fleet/workers/w03/reviews/20261203T2335Z-publication-support). The full Lean proof, faithful proposed statement and kernel receipt remain in [the immutable worker checkpoint](https://github.com/tharunekam/math-work/tree/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof).

This is an ordinary community **proposal** PR. Its later admission, statement review, official project proof verdict and clean proof submission remain separate required steps. The full argument is complete; project acceptance is not recorded.

The present chat's Brave plugin reported missing originating browser context; its CLI was unauthenticated. The active owner's separate signed-in Brave session reported network errors for normal and draft editor creation. The GitHub connector previously returned 403 for upstream creation. The alternative editor route documented in the immediately preceding checkpoint has therefore already been tried by the owner. No credentials, private browser context, private keys or service tokens are included.

## Completed owner reconciliation

The w07 state at [`9bb4459328c802b6b93a07398833b82e26b790ad`](https://github.com/tharunekam/math-work/blob/9bb4459328c802b6b93a07398833b82e26b790ad/research/math-fleet/workers/w07/STATE.json), updated 00:33:42 UTC, records the exact Nikoghosyan filing as submitted, queued and unmerged. The earlier missing-state recommendation is historical and resolved. This review did not write the live worker's state.

[Signed-receipt audit](w07-publication-review/REPORT.md) · [Reconciled state extract](w07-publication-review/OWNER_RECONCILED.json) · [Whole-target proof and source-scope audit](whole-proof-receipt-review/REPORT.md)

## Publication integrity

All files in this checkpoint are UTF-8 text. `MANIFEST.json` binds each included file to its byte length, SHA-256 and Git blob. The signed batch bodies and receipt bodies in the w07 audit are byte-identical to the public site responses and were independently signature-verified. Only the support branch owned by this reviewer is updated. Active worker branches, the shared control ledger, submission branches and upstream state are unchanged.

