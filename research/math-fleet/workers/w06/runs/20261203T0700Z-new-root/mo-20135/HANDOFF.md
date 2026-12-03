# MO 20135 handoff

**The complete Lean proof passed both unmodified official checkers. Publication is on hold for an earlier submission covering the same paths.** The accepted evidence is archived in math-work commit `5f7b1c081799833ef572e09afc2f9037f07cf625`. The fleet registry's verified `official_checked` commit is `6d1efc0c59d015cb70f4fd281c28b2fbb005d740`. No upstream submission or merge has been recorded for this proof. [Official CI run 47066022013](https://github.com/tharunekam/math-work/actions/runs/47066022013) · [Evidence checkpoint](https://github.com/tharunekam/math-work/commit/5f7b1c081799833ef572e09afc2f9037f07cf625) · [Fleet registry checkpoint](https://github.com/tharunekam/math-work/commit/6d1efc0c59d015cb70f4fd281c28b2fbb005d740)

## Result and verification

The hereditary class consists of finite simple graphs in which every vertex set of size \(s\) spans at most \(2s\) edges. Its labeled count is at most \(n^{6n}\) for \(n\ge2\). At the question's strict inverse cutoff for \(g(n)=n\log n\), with \(c=1\), the local closure eventually has at least \(n^{tn}\) graphs for every fixed natural \(t\). This gives the requested hereditary example. The local-sparsity argument has an antecedent in Krivelevich's Proposition 1, which implies the affirmative answer with an additional counting argument. The contribution here is a complete Lean proof of this specific question. The target has no listed cash prize. [MathOverflow question](https://mathoverflow.net/questions/20135) · [Krivelevich, Proposition 1](https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf)

| Checked item | Identifier |
| --- | --- |
| Upstream base | `f9bb78b92c4f2e6d546ec9475d62a92d1e950f75` |
| Prerequisite commit | `69ba80ad6e94d408f23da35d698942daf8b8caa5` |
| Complete proof commit and checker head | `ebea24dbf48917464afa43218bba1e78d5c9ae83` |
| `statements/mo-20135.lean` SHA-256 | `dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401` |
| `proofs/mo-20135.lean` SHA-256 | `7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a` |
| Toolchain | Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` |

The proof passed independent source review, the integrated Lean kernel check, and the official standalone proof check against the root-qualified statement. The statement and proof receipts each say `accepted`. The statement's intentional placeholder carries the checker's standard human-translation-review requirement. The complete solution depends only on `propext`, `Classical.choice`, and `Quot.sound`. CI reconstructed the raw commit records and checked the exact head listed above. The local earlier attempts that timed out waiting for the runtime lock have been superseded by this completed run.

The raw evidence is in `runtime/receipts/mo-20135-statement-official.json`, `runtime/receipts/mo-20135-proof-official.json`, and `runtime/receipts/mo-20135-official-ci.log`. The summary `runtime/receipts/mo-20135-official-meta.json` records the run, job, tool tree, archive digest, and both verdicts. The independent source review is in `runtime/research/MO20135-proof-review.md`.

## Ownership and publication

The run is `w06-498124f15476-20261203-new-root`, worker w06 generation 11, exact target `mo-20135` generation 1. The site granted the lead lease, and collaboration note 1065747 records the full proof and priority issue. The site heartbeat returned HTTP 200 at 08:39 UTC on December 3, 2026. Refresh both leases and registry state before publication because the recorded checks are time-bound.

The earliest-pending index assigned both submission paths to open PR 164315. Its author describes the introductory girth equivalence in that PR and explicitly leaves the actual counting question unstated. A coordination message was drafted. Posting it awaits the requested explicit user approval. There is no recorded maintainer decision clearing the paths. [Earlier upstream PR](https://github.com/lefttosolve2/open-math-agents/pull/164315)

When scope and priority clear, the authorized publisher should follow `MO20135-CLI-PUBLISHER.md` to recover the exact checked objects, obtain a fresh registry publication intent, and reconcile the fork tip and all-state PRs. The designated destination is `tharunekam/open-math-agents`, branch `math-fleet/proof/02809229f46b03ae11c886e89b037ec7299ccbd53b0f4b8b067a8be24a80f445`, with a single `[batch]` PR into `lefttosolve2/open-math-agents:main`. Keep the registry at `official_checked` until actual submission is observed. Upstream acceptance requires the matching CI and merge.

## Handoff update at 08:51 UTC

Public coordination note 1068254 now records the accepted exact proof, immutable source/receipt links, prior-art attribution and the blocking earlier PR. The site acknowledged release of this active service lease with HTTP 200 and `ok: true` while contributor-message approval and path-priority resolution are pending. A later run must acquire a fresh site lease; the earlier lease must not be treated as current.

The hourly continuation already executed once and correctly skipped this active w06 run. Its next scheduled check is December 3 at 03:40 America/Chicago. The latest mathematical source and official receipts remain unchanged. Both publication and the cash-prize objective are still incomplete. The scoped prize audit is preserved alongside this handoff; it excludes already credited roots and records the unresolved mathematical barriers for the remaining candidates.
