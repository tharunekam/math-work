# MO 20135 exact candidate and publication handoff

Updated 2026-12-03 08:07 UTC. Status: complete ordinary proof; all mathematical Lean components checked; final integrated candidate under verification. No official full-target acceptance, no upstream PR, no upstream merge, and no prize claim.

## Exact files and ownership

* Target: `mo-20135`, the actual hereditary graph-counting question at https://mathoverflow.net/questions/20135 .
* Prerequisite: `statements/mo-20135.lean`, SHA-256 `dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401`.
* Proof: `proofs/mo-20135.lean`, SHA-256 `7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a`.
* Local exact checker commit: `ebea24dbf48917464afa43218bba1e78d5c9ae83`, based on canonical upstream main `f9bb78b92c4f2e6d546ec9475d62a92d1e950f75`, with only the statement and proof added across two private commits.
* Private prerequisite commit: `69ba80ad6e94d408f23da35d698942daf8b8caa5`.
* Worker: w06, run `w06-498124f15476-20261203-new-root`, worker generation 11, target generation 1. Read and CAS current CONTROL.json; these tokens are not perpetual authorization.
* Canonical eventual submission branch: `math-fleet/proof/02809229f46b03ae11c886e89b037ec7299ccbd53b0f4b8b067a8be24a80f445`.
* Owner fork: `tharunekam/open-math-agents`; upstream target: `lefttosolve2/open-math-agents:main`; use one `[batch]` pull request.

The proof constructs the hereditary class in which every vertex set spans at most twice as many edges as vertices. Its speed is at most n^(6n). Its local closure, with the source cutoff c*g^{-1}(n) and c=1, eventually has at least n^(tn) graphs for every t. All counting and asymptotic lemmas appear in the proof file; no separate helper imports are needed.

## Evidence and precise current limitations

The statement and final proof both pass the unmodified official linter. All component files have kernel/axiom receipts. The complete proof has passed independent source review bound to the final hash and checked against the local Git blob. Two integration attempts identified ordinary Lean elaboration issues (an unavailable choose-positivity lemma name, then a changed simp lemma). The final candidate fixes these using a direct argument and the original working simp lemma. Do not call the final file kernel-checked until its complete recheck finishes.

The initial official checker attempt exited 75 while obtaining the common exclusive runtime lock. No official checker ran in that attempt, and this is not a mathematical rejection. All three child agents confirmed they had no stale compiler or Lake sessions. Do not delete, replace, or bypass another worker's lock.

Use the pinned compiler Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The checker SHA-256 is `28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf`; linter SHA-256 is `177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f`. The seven relevant harness files were byte-identical between the original runtime main pin and the newer upstream main.

The private runtime sets OMA_CHECK_GIT_SOURCE=1, so both exact files are committed before checking. Use the existing runner and hold the canonical exclusive lock for the entire unmodified check.sh. The final verdict paths are runtime/receipts/mo-20135-statement-official.json and runtime/receipts/mo-20135-proof-official.json. Their absence means no official result exists.

## Publication obstacle

PR https://github.com/lefttosolve2/open-math-agents/pull/164315 is still open and adds `statements/mo-20135.lean`. Its author explicitly states that it only formalizes the motivating girth equivalence, not the actual counting question. Neither statement nor proof existed on the observed upstream main. There is no known competing proof of the counting question, but the queue enforces priority by file path, so that statement PR can block this complete result. The earliest-pending endpoint returned HTTP 503, leaving its live index entry unverified. Do not blindly send duplicate batches or change the mathematical target to the girth observation to obtain a merge.

Current batch rules support a statement and its proof together. The server checks statements first, then proofs; an earlier-priority rejection of the statement blocks the proof. The 48-hour hold concerns credit after the prerequisite lands, not a guarantee of review or merge. If the earlier path conflict remains, preserve a reviewable complete result and resolve it through the authorized upstream process before declaring publication successful.

The site claim endpoint returned `queue_state_unavailable` without a lease on both attempts. The site's open-rejections endpoint also returned HTTP 503. No offline or service lease was invented. The internal exact-target claim is recorded in the fleet registry.

## Completion gates

1. Confirm the current worker/target lease and reconcile exact upstream paths and all-state PR search.
2. Finish the integrated kernel check and both official checks on the exact files. Record the exact target guard and allowed-axiom audit.
3. Preserve the full proof, statement, independent review, source pins, and accepted verdicts on w06. The registry evidence must distinguish local verification from upstream acceptance.
4. Resolve earlier statement-path priority. Prepare a clean submission commit off fresh upstream main; recheck if its prerequisites or proof bytes change.
5. Record official_checked and durable publication intent before pushing the canonical publication ref/opening the authorized batch. Following any timeout or HTTP 502, look up an existing branch/PR before retrying.
6. Record submitted only after observing the actual upstream PR and exact head. Record accepted only after upstream merge with exact proof/head/check evidence.

## Attribution

The random local-sparsity method is published, notably Proposition 1 of Michael Krivelevich, Finding and using expanders in locally sparse graphs (2018), https://www.math.tau.ac.il/~krivelev/finding_expanders.pdf . That proposition implies the affirmative answer by a short counting argument. No historical-priority claim is supported. This target has no listed cash prize. The contribution is a complete precise answer and Lean formalization, once verification finishes.
