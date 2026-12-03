# Independent actual receipt review: all-index integrality

**Verdict: PASS for the literal all-index integrality specialization.** Owner [run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687), job 141659157006, succeeded at commit `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`. This review independently binds the actual artifact, all 28 source files, the manifest, verifier, workflow and complete 198-declaration axiom audit. No compiler was rerun and no remote state was changed.

## Statement established

The public theorem `OMA.Research.A086811.scaledCyclotomic_is_int`, together with its final literal guard, establishes that for every natural number n ≥ 2 and every prime q > n,

\[
(n\,\operatorname{primorial}(n))
\sum_{d\mid n\,\operatorname{primorial}(n)}
\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}\in\mathbb Z.
\]

The coefficients and displayed equality are over the rationals; the multiplier and divisor set use the exact natural number n·primorial(n). No coefficient identity, parity premise, additional prime-avoidance assumption, or restriction to even n remains in the final statement. The proof supplies the actual coefficient expansion for n ≥ 5 and covers n = 2, 3, 4 using the exact small-index and even-index interfaces.

I read the [final theorem](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexIntegrality.lean) and [literal guard](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean) at the successful immutable commit. Both entire files are byte-identical to the independently reviewed 87fcf235 versions. Their SHA-256 values are respectively `0ce82703fee4d1b03d2a9ba91db8667514be1d87e82220a52280ecbd0bd8758f` and `62327b8ce0c4dd08072d083d8690d81ad34a88db7d10ef3e5f24cf6fe375dcd0`.

## Actual evidence

Artifact 15351011595 is 16,602 bytes. Its ZIP SHA-256, `96c187bdee6e07a2f4124d62f91e10947045cb02be9b8b49ef8aaddf68536276`, matches live GitHub metadata. All 33 regular archive members match the extracted bytes: the receipt, all 29 proof/audit logs, and three setup logs. No path escapes or duplicate archive names were accepted.

The [manifest](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/verification_manifest.json) has SHA-256 `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635` and Git blob `571f007e4f7b4782fd22e1b20244de88012f1e9d`. Each of its 28 source files was independently retrieved at the successful commit. Every source SHA-256 matches both the manifest and actual receipt; every Git blob and byte count matches the pinned directory listing.

All 28 source/guard compilations and the separate axiom audit have actual exit code zero. An independent parser matched exactly 198 unique axiom reports, in manifest order, to the receipt. All sets are contained in `{propext, Classical.choice, Quot.sound}`; the final theorem uses exactly those three. No proof log contains a compiler error or `sorryAx`. Reconstructing the root-qualified audit source reproduces SHA-256 `feb74b6c2418efb7e545470d072d0d4c8e4ae0599df9cc1f133168107b17d21c`.

## Execution and scope

The exact verifier has SHA-256 `19f913197b34dd3396fbb679f20dd421d32e9afcd51ab07bdafcbd4ea9ff9ae5`. I read its validation, compilation and axiom-verdict logic and revalidated the full source/declaration/import inventory offline with native process execution disabled. The runner copies the checked bytes into a new evidence directory, compiles every module into a fresh build directory, then imports the final guards for the full audit. Its verdict rejects failed compilation and missing, duplicate or forbidden required axiom reports.

The workflow is confined to the selected repository and w07 branch. It checks out the triggering commit, disables persisted checkout credentials, grants only contents-read permission, and pins every action to a commit. It saves dependency caches before candidate compilation. The proof subprocess receives an explicit environment whitelist rather than GitHub credentials.

Runtime evidence identifies Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`; all nine dependency revisions match the checked pinned graph. Compiler-binary and root Mathlib import hashes are recorded. The receipt also explicitly records reuse of prebuilt imports without rebuilding or attesting their origin; this review preserves that hosted-runtime trust boundary.

This is a receipt, source, verifier and literal-endpoint review, not an independent ordinary re-proof of all 198 declarations. Its accepted scope is **integrality for every allowed index and prime**. General nonnegativity, novelty, official catalog acceptance and the full parent conjunction are not established.

Full byte inventories, actual check records, runtime hashes and explicit claim boundaries are preserved in the accompanying `TRIAGE_OWNER_ACTUAL_RECEIPT_REVIEW.json` and `TRIAGE_SNAPSHOT_BINDING.json`.
