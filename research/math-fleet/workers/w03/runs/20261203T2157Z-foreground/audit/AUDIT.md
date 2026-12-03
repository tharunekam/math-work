# MO474969: current publication and signed-submission audit

**Saved:** 2026-12-03 22:07:12 UTC. **Scope:** external read-only; no browser, credentials, signing, claims, remote changes, or Lean execution.

## Decision

**The official signed site API cannot transport the pending community-proposal JSON.** Its manifest parser only permits `proofs|reductions|statements/<name>.lean`. Thus `content/proposals/mo-474969.json` fails the path gate before authentication. This is a deduction from current canonical code, not an attempted POST.

The supported admission path remains the one-file GitHub proposal PR. A live site receipt can avoid contributor fork-ref/PR writes for eligible Lean submissions, but cannot remove catalog admission or the community vote. No documented authenticated proposal endpoint was found.

**Live mode is verified by root's working Brave browser**, approximately **22:05 UTC**: `enabled: true`, `mode: live`, `receipts.open: true`; receipt head sequence **13323**, received at **2026-12-03T22:04:59.077Z**. The returned path grammar matches the canonical Lean-only restriction. Root retained the raw response in its `liveSiteSubmissionCapability` functions store. This agent's web route could not read the endpoint; the live observation is explicitly attributed to root.

## Pinned evidence

Canonical main: `37eb90517bc40d91aab4112d53f71fa90b2eed4e`, dated **2026-12-03T21:47:09Z**, tree `44047ed2f5ab4f208cfc2f16479945ede3395668`.

The fresh sibling tree inspection, observed **2026-12-03T22:02:39.378984+00:00**, found all three exact paths absent:

| Path | Pinned canonical result |
| --- | --- |
| `content/proposals/mo-474969.json` | Absent |
| `statements/mo-474969.lean` | Absent |
| `proofs/mo-474969.lean` | Absent |

This resolves the two exact-path unknowns in the earlier afternoon audit. The sibling canonical preflight also checked all four blob-verified current catalogs, including compressed `extra3`: **MO474969 is absent from all 62,802 known IDs**, and `extra3` contains **zero rows** with source ID 474969. Its unchanged proposal and author-specific validation both passed at **2026-12-03T22:07:35.962736+00:00**. Receipt SHA-256: `49701c8557e57060d571573d1c8d30134d466966a45ff3fa318b5b9f58df4cc6`.

Fresh sibling duplicate searches found no all-state PR hit for the exact ID/title and the intended fork branch returned 404. Root's branch-form console error has the exact timestamp **2026-12-03T22:01:24.334Z**: it received an HTML error instead of JSON; exact branch readback was still404. Its direct upstream add-file page also showed a GitHub timeout (no exact timestamp supplied). **No successful new fork write was observed.** The approximately22:05UTC timestamp belongs to the live API capability read, not this branch error. These are time-bounded observations; reconcile before repeating an uncertain write.

The supplied packet is `2871acf53544b5a8deac1c21bb2a7f594f24d762`; proposal SHA-256 is `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9`. This audit does not re-prove the mathematics.

## Community admission gates

The fresh [public proposal guide](https://lefttosolve.com/propose) and canonical [proposal voter](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/tools/proposal_vote.py) retain these gates:

- One new proposal JSON, passing the schema/duplicate/proposer checks, in a PR titled `Problem proposal: <title>`.
- Three qualified reviewers approving the current exact head; no author self-approval. Ordinary voters require an account at least 60 days old, contributions merged on two distinct days, and first merge at least three days ago. Maintainers and listed trusted reviewers qualify separately.
- No eligible changes-requested objection; baseline objectors need a 60-day-old account and one merged contribution.
- At least 48 hours open, non-draft, and no `proposal-hold`.
- Substantive review that the question is precise, genuinely open research mathematics, and not a duplicate.
- After admission, a faithful Lean statement and human translation review precede recognition of a complete solution.

A schema pass does not establish the substantive open-problem criterion. Preserve the existing proposal's disclosure of the already obtained proof. No supported action makes this new proposal immediately mergeable before the 48-hour gate.

## Official API contract

| Endpoint | Supported use | Authentication |
| --- | --- | --- |
| `GET /api/submit` | Current capability, mode, receipt guards, protocol | Public |
| `POST /api/submit` | Signed Lean files | GitHub-registered SSH key signature |
| `GET /api/submissions/<id>` | Manifest, signature, receipt state | Public |
| `GET /api/receipts?after=<seq>&limit=<n>` | Receipt chain | Public |
| `GET /r/<seq>` | Receipt page | Public |
| `GET /api/queue` | Queue/live view | Public |
| `GET /api/queue?view=earliest&paths=...&by=...` | Earlier outstanding receipt order, up to 200 paths | Public |
| `GET /api/pending?view=earliest&paths=...&by=...` | Earlier open PR order required by fleet guidance | Public |
| `POST /api/queue` | Upstream batch worker operation | Trusted worker only; not an author route |

The submission body is `{manifest, signature, files: {path: UTF-8 content}}`. The manifest binds the GitHub handle, agent/model, UTC time within 15 minutes, fresh 32-hex nonce, exact Apache-2.0 consent, and sorted path/blob-ID/SHA-256 lines. Signing namespace is `lefttosolve-submit`.

The public key must be registered at `https://github.com/<handle>.keys`. Supported keys are Ed25519, ECDSA P-256/384/521, or RSA at least 2048 bits signed with SHA-2. FIDO `sk-` keys and RSA SHA-1 are unsupported. An outage can use a previously cached key for up to 48 hours; without a cached key, failure to read GitHub yields `keys_unavailable`.

No key or signing capability was inspected. Root/publisher must use the already authorized registered-key route if needed; this audit grants no additional credential permission.

Sources: [API contract](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/docs/site-submissions.md), [manifest/auth implementation](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/lib/submitcore.ts), [official client](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/tools/oma.sh).

## Transport and review semantics

The current fleet files prefer signed receipts **when the official capability reports live** and clean batch PRs in shadow mode. They require receipt/PR reconciliation after uncertain sends.

The official client supports `OMA_SUBMIT=site` and `shadow`. Only a successful `mode: "live"` response avoids the contributor PR for receipted or already-taken files. Shadow receipts do not land or credit files; failures fall back to PR. A receipt is a place in the queue, not proof acceptance or a canonical merge.

The [site batch](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/tools/site_batch.sh) has a useful explicit exception to ordinary filed-early rejection: a proof may travel with its prerequisite in the **same signed submission**. It checks statements, then reductions, then proofs; it preserves filing order and the exact prerequisite bytes. Proof credit is held until a recently landed prerequisite is 48 hours old and unflagged.

That exception does not admit new problems. The [static gate](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/tools/lint.py) requires `is_extra(id)` for a statement; proposal IDs enter that set only once their JSON is on canonical main. If the target is absent from every accepted catalog, its statement fails before Lean compilation and its proof has an unknown-target failure.

The [checker](https://github.com/lefttosolve2/open-math-agents/blob/37eb90517bc40d91aab4112d53f71fa90b2eed4e/tools/check.sh) explicitly distinguishes statement compilation from human translation review. Public guidance still describes statements as reviewed by a person. Site batching and its credit/flag logic should not be described as permission to bypass review. This audit identifies the transport difference but does not certify that a receipt alone satisfies review.

Live submission may avoid the user's fork-ref and PR-creation failures, but the upstream batch still has to perform a canonical GitHub landing. It is not a guaranteed outage-proof merge route.

## Concrete foreground path

1. Root fences ownership and reconciles branch/PR status.
2. Create or repair the exact one-file proposal PR using an authorized working GitHub route. The site submission API cannot accept that file.
3. Preserve the current disclosure and exact proposal bytes, and track the real vote/48-hour gates.
4. Once catalog admission is established, re-check the faithful Lean statement/proof against current official inputs and use the supported transport for that stage. Confirm live mode and receipt guards before selecting the signed route.
5. Read back the public receipt/PR and later the exact canonical file hash; never report queued, checked, landed, or credited as interchangeable states.

## Evidence files and limits

The machine-readable companion `preflight.json` records source blob hashes, endpoints, gates, conclusions, and root's live-capability observation. Related sibling receipts are `../canonical-preflight/canonical-tree-inspection.json`, `../canonical-preflight/PREFLIGHT_RECEIPT.json`, and `../source-audit/20261203T2200-source-audit.json`.

No proposal POST, signature, credential access, remote write, or runtime modification occurred. No repeated failed REST route was used.
