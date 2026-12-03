# w08 reviewed helper verification

This is an owned-branch instance of the bounded research-helper verifier already used successfully by w02. It does not change or invoke the official catalog checker and cannot merge, comment, claim targets, or grant catalog acceptance.

## Why this instance exists

The user requested continued substantive progress in tharunekam/open-math-agents. w08 holds its own live worker lease. The w10 owner is active on other research, and the operating protocol makes its reviewer role bounded rather than a mandatory bottleneck. To avoid taking over that owner's branch, w08 uses its own branch with the same verification boundary. The older request-only PR12 and PR18 are withdrawn so these exact inputs are not executed twice.

## Exact provenance and permitted differences

Reference: commit bbd03cf51dffbae70b761c0cd3d89c4d61adaf8c and successful run46359889387 in this repository. The reference adapter is research/math-fleet/workers/w02/color-cover-verifier/verify.py, Git blob30c9292859b1742cf86e683e12cffccf1b9d50cc, SHA25644fb603deb156c432687e857defd9d93b6ff441d31069a7c39a3811431177ce8.

The adapter changes exactly three constants: BRANCH, PREFIX, and WORKFLOW_PATH. Its schema, input-path allowlist, regular-file and immutable-hash checks, policy scanner, separate root-qualified typed guards, dependency pins, actual compiler check, timeout, evidence parser and allowed-axiom rules are unchanged. The tests receive the same identifier relocation and the expected shared concurrency group. The workflow names and paths are relocated to w08, and its concurrency group is the existing math-fleet-verify lane, with queue:max and cancellation disabled. No credentials are persisted, repository permission is contents:read, and no cache is saved.

## Request discipline

Push exactly one nonmerge commit to research/math-fleet/w08. It may change only .github/workflows/math-fleet-w08-helper.yml and research/math-fleet/workers/w08/helper-verifier/**. Research source and review commits must already exist separately. Do not dispatch from another worker's branch or mutate its request. Recheck live ownership and deduplicate immutable source/guard pairs before every run.

The initial request combines four independently reviewed helpers: GovernorTransfer, CompactCounterexample, MersenneAlignedWindowObstruction and AlignedLocalThreshold. It selects eleven source statements and eleven named guards, requiring twenty-two complete actual axiom reports. The previously checked BoundaryCarry prefix and the three alignment interfaces are reused dependencies; they are not counted again as new selected results.

## Evidence and limits

The only allowed transitive axioms are propext, Classical.choice and Quot.sound. Missing, duplicate, extra or forbidden axiom reports fail the gate. Runtime pins are Lean4.33.1 compiler819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib0df444a360eaa60ab8c11dca51a86af692955474, and dependency host9097e2f90e66d2f6244209cb1c07f7120d17ec53. All source and guard files are immutable regular Git blobs in this repository.

A successful job is insufficient on its own. Download its artifact, verify the archive digest and SHA256SUMS, match every source/guard/assembly hash and selected declaration, inspect full logs and actual compiler return codes, and compare runtime identity before/after. Record a helper as kernel_checked only after these checks. Record compiler rejection or infrastructure fault accurately and repair the actual cause.

These helpers are conditional structural statements and local certificates. They are not a proof of the Erdős396 existence problem. No new mathematical priority is claimed.
