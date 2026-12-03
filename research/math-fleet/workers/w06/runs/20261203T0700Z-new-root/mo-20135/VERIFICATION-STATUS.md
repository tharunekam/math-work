# MO20135 verification and publication status

Updated 2026-12-03 08:43 UTC. The full graph-counting statement and complete proof have passed the unchanged official checker in an isolated GitHub Actions run. No upstream PR for this full solution has been opened, and no upstream merge is claimed.

## Verified artifact

| Item | Exact identity |
| --- | --- |
| Target | `mo-20135`, the actual hereditary graph-counting question |
| Statement | `statements/mo-20135.lean` |
| Statement SHA-256 | `dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401` |
| Proof | `proofs/mo-20135.lean` |
| Proof SHA-256 | `7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a` |
| Exact checked Git HEAD | `ebea24dbf48917464afa43218bba1e78d5c9ae83` |
| Upstream base and checker revision | `f9bb78b92c4f2e6d546ec9475d62a92d1e950f75` |
| Checker tools tree | `3e951aefba1a5adc15699d4bc3a97925da514d05` |
| Accepted checker run | https://github.com/tharunekam/math-work/actions/runs/47066022013 |
| Completed job | `144113115808` |
| Immutable receipt checkpoint | `5f7b1c081799833ef572e09afc2f9037f07cf625` on `tharunekam/math-work` |

The full integrated Lean compile exited zero. The exact statement guard passed, and the axiom audit contains only `propext`, `Classical.choice`, and `Quot.sound`; it contains no `sorryAx`. Both unchanged `tools/lint.py` invocations and both unchanged `tools/check.sh` invocations passed. The statement verdict explicitly still requires human review of the translation. Separate source/statement review by `/root/runtime_audit` passed and was bound to the exact final source hashes.

Raw official verdicts, the complete completed-job log, an evidence envelope, the integrated verification source, and the assembly script are preserved under this target directory. The checker run reconstructed the exact already-checked Git commits from preserved raw commit objects, asserted their trees and hashes, and verified the canonical tool and dependency pins. It did not change the checker, loosen axioms, or use another worker's runtime lock. Two earlier local attempts exited 75 before the common runtime lock was available; those were resource deferrals, not proof rejections.

## Ownership and blocker

The internal record was promoted to `official_checked` at control commit `6d1efc0c59d015cb70f4fd281c28b2fbb005d740` and read back. The active run is `w06-498124f15476-20261203-new-root`, worker generation 11, exact-target generation 1. Current ownership must always be read afresh; these historical identifiers do not grant perpetual permission.

The site granted the exact target's lead lease with no teammates. The secret token remains private. Public PLAN note 1065747 records the full proof and the publication obstacle. A heartbeat returned HTTP 200, role lead, no teammates and no new notes at approximately 08:39 UTC.

The latest checked earliest-pending index reserves both `statements/mo-20135.lean` and `proofs/mo-20135.lean` to https://github.com/lefttosolve2/open-math-agents/pull/164315 . That PR is still open. Its own body expressly says that it states only the introductory girth equivalence and does not state the counting question. No competing full proof of the counting question was found. This is a real path-priority obstacle, not permission to duplicate, rename the target, or substitute the introductory observation. A draft `[batch]` is processed by the same bot and does not avoid the obstacle.

A concrete coordination comment is saved in `coordination-comment-draft.md`. Explicit permission to send that message to the other contributor was requested asynchronously in the user's chat; no approval or posted comment has been observed as of this update. Pending source/priority clearance, the complete checked result remains available to the CLI publisher. The publisher must check fresh status, acquire the appropriate lease, authorize publication, and reconcile every ambiguous fork/PR write before retrying.

An hourly continuation task has been created and confirmed enabled. It shares w06's lease, skips overlapping active sessions, resumes from the current worker state, and records completion only after the exact proof lands upstream. Its private automation identifier is not stored in this public repository.

## Scope and credit

The theorem constructs the hereditary class of graphs in which every vertex subset S spans at most 2|S| edges. The class has labeled speed at most n^(6n). With the original inverse n log n cutoff and c=1, its local closure eventually contains at least n^(tn) labeled graphs for every natural t.

The probabilistic local-sparsity technique is published, including Proposition 1 of Michael Krivelevich's *Finding and using expanders in locally sparse graphs*. The contribution here is the complete precise answer and Lean formalization; historical novelty is not established. This target has no listed cash prize, and no prize or payout is claimed.

## Handoff update at 08:51 UTC

Public coordination note 1068254 now records the accepted exact proof, immutable source/receipt links, prior-art attribution and the blocking earlier PR. The site acknowledged release of this active service lease with HTTP 200 and `ok: true` while contributor-message approval and path-priority resolution are pending. A later run must acquire a fresh site lease; the earlier lease must not be treated as current.

The hourly continuation already executed once and correctly skipped this active w06 run. Its next scheduled check is December 3 at 03:40 America/Chicago. The latest mathematical source and official receipts remain unchanged. Both publication and the cash-prize objective are still incomplete. The scoped prize audit is preserved alongside this handoff; it excludes already credited roots and records the unresolved mathematical barriers for the remaining candidates.
