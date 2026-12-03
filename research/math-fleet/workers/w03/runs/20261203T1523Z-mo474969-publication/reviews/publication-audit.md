# MO474969 publication preflight

**Receipt written:** 2026-12-03 15:24:23 UTC. **Check date:** 2026-12-03. The exact timestamps of individual network calls were not recorded. This is the completed read-only preflight before root's Brave UI publication, not a monitor of later writes.

## Decision

The next eligible submission is the unchanged, one-file community proposal. No existing fork branch or upstream pull request was found. The proposal is absent from the pinned canonical main, and its validator, catalog inputs, and accepted-proposal directory are unchanged from the successful prior validation. The latest exact statement and proof paths remain unresolved because GitHub returned transport errors; those failures must not be described as absence.

## Pinned state

Canonical repository: [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents). Latest main read: [1a446866ad793b8be99a95eea6187c67a2e288d8](https://github.com/lefttosolve2/open-math-agents/commit/1a446866ad793b8be99a95eea6187c67a2e288d8), commit time **2026-12-03 15:14:00 UTC**, root tree `7525dfb7685a6d9ee0673f67a54c1f37f426fe28`. The commit time is not the observation timestamp.

| Check | Result |
| --- | --- |
| Exact fork proposal ref | HTTP 404 for `math-fleet/proposal/mo-474969-924dd6484693`. |
| Fork access control | Main read succeeded at `56760f436cefa26a5d6485a197affaab8f9e3aba`. |
| All-state upstream PR searches | No results for `474969` or the exact branch. |
| Direct all-state upstream pulls, exact `tharunekam:<branch>` head | Empty array; independently corroborates indexed searches. |
| `content/proposals/mo-474969.json` | Absent. Fresh subtree `17ba198790a6fd4cfc3b225a1ea58da46be0986f` matches the complete cached tree containing only README.md. |
| `statements/mo-474969.lean` | **Unresolved on fresh main.** Contents 429, tree transport failure, path-history 429. |
| `proofs/mo-474969.lean` | **Unresolved on fresh main.** Contents 429, tree timeout, path-history internal error. |

Both unresolved paths were verified absent at the earlier base `7a8ce44bd50aaab142bd743ae17bc552fc73b00c`; that is historical evidence only. The read-only API routes were stopped after the bounded failures.

Pinned follow-up URLs: [statement](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/statements/mo-474969.lean) and [proof](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/proofs/mo-474969.lean). Root is handling these through Brave.

## Proposal integrity

- File: `content/proposals/mo-474969.json`, 1,669 bytes.
- SHA256: `924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9`.
- Git blob: `9bfd340fae10eb604d805fb451a63544a02d019d`.
- Title: **Problem proposal: A binomially weighted product inequality for factorial ratios**.
- Proposer: `tharunekam`.

The previous successful receipt is `runtime-audit/current-proposal/proposal-validation-receipt.json`, checked at **2026-12-03T13:57:23.872212+00:00** against `7a8ce44bd50aaab142bd743ae17bc552fc73b00c`. Its checker exited 0, author check had no errors, and neither the id nor normalized title was in the catalog.

Fresh canonical metadata confirms unchanged blobs for `data/catalog.json`, `data/extra.json`, `data/extra2.json`, `data/extra3.json.gz`, and `tools/proposal_check.py`; all hashes are preserved in `preflight.json`. The accepted-proposal subtree is unchanged too. Therefore the exact prior schema, author, and duplicate-check inputs remain valid. No validator or Lean compilation was rerun. The source MathOverflow thread and prior-art search were not repeated in this publication-only pass.

## Current admission rules

The [proposal README](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/content/proposals/README.md), [voting implementation](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/tools/proposal_vote.py), and [contribution rules](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/CONTRIBUTING.md) are byte-matched to the freshly observed canonical blobs.

1. The PR title begins `Problem proposal:` and the diff adds exactly the one proposal JSON file. No other changes; no more than 400 changed lines or 20 KB.
2. The trusted validator from main must pass, including duplicate checks and proposer matching the PR author.
3. Three eligible reviewers other than the author must approve the **exact current head commit**.
4. There must be no outstanding qualified objection. An objection on an earlier head still counts.
5. The PR must have been open at least **48 hours**, must not be a draft, and must not carry `proposal-hold`.

A voter must be a user account, not a bot. A listed trusted reviewer qualifies through that route. Otherwise the account must be at least 60 days old and either have admin/maintain/write permission or have PRs merged here on at least two different UTC days, with the first merge at least three days earlier. For objections, one merged contribution is sufficient, preserving the age/trusted/maintainer rules.

Reviewers must assess genuine openness, precise research content, and absence of duplication. The exact proposal transparently discloses that we have obtained a full ordinary and standalone Lean proof. **Community suitability and admission are not guaranteed by schema validation.**

The current [proposals workflow](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/.github/workflows/proposals.yml), blob `2f584dac8450f770429a77bac207cbdac3b43714`, declares **workflow_dispatch only** and no cron. The README still says every 30 minutes; that cadence requires an external dispatcher. Recent-run timing was not observable through the available endpoint, so no particular execution time is promised.

## Concrete handoff

1. Root fences ownership and reconciles the two unresolved current exact paths.
2. Publish the existing proposal bytes on `tharunekam/open-math-agents`, branch `math-fleet/proposal/mo-474969-924dd6484693`, based on canonical main. Verify that the diff contains exactly one added JSON file, then open the titled proposal PR.
3. Complete independent community admission.
4. Submit the faithful `statements/mo-474969.lean` for human review and canonical merge. The cached statement README says a merged human-reviewed statement is what makes an unformalized problem a provable target.
5. Run the unmodified official checker against that admitted statement, then follow the clean fleet proof-publication path.

[VERIFY.md](https://github.com/lefttosolve2/open-math-agents/blob/1a446866ad793b8be99a95eea6187c67a2e288d8/VERIFY.md), freshly read at blob `21d43dbbcb590678d0759e0e69676040b9d73ea0`, distinguishes standalone compilation from official acceptance. The proposal stage does not justify a publisher-ready proof marker or an official accepted verdict.

## Ownership information supplied by root

Root reports ownership of w03 generation 7 and mo-474969 target generation 4 at commit `ccf8f9462109ad85b4e14317a0142c4b5d832866`. This is parent-supplied coordination, not an independently re-read registry fact in this audit.

The saved packet reference supplied by root is math-work commit `8216b37d7245fefce8f6b8f04195f6a8f3b05fa5`, under `research/math-fleet/workers/w03/runs/20261203T1345Z-ownership-continuation`.

No claims, remote files, branches, PRs, browser state, runtime, or caches were changed. The only writes authorized for this follow-up are this audit and its JSON receipt.

