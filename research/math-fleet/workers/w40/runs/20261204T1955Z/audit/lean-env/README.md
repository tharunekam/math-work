# Pinned hosted Lean checker packet template

This directory is an unexecuted template, not a proof receipt. No candidate or target is claimed here. It preserves the harness from successful math-work run [47399804221](https://github.com/tharunekam/math-work/actions/runs/47399804221), evidence commit `93bd5c2f86ce80e0a8cafa18157a33dccf1e8f05`.

## Contents

- `verify.py`: exact generic one-proof request driver from that successful run. Git blob `19033486cf2d715770470fe9f608583333422ede`; SHA-256 `8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4`.
- `workflow.yml.template`: scoped push-only workflow; replace every `__...__` token before publication.
- `request.template.json`: request schema 2 with deliberately invalid placeholders. It cannot be mistaken for a complete runnable request.
- `inputs/runtime/elan-init.sh`: archived official installer, byte-checked against SHA-256 `a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53`.
- `inputs/runtime/lean-toolchain` and `lake-manifest.json`: exact source files at Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- `reference-verify.py`, `reference-request.json`, `reference-workflow.yml`: original successful example for comparison only. Its MO489584 target and its checker pin are not the new task.
- `PROVENANCE.json`: source identities and observed upstream main.
- `checker-git/`: tree-filtered read-only local Git object store for upstream commit `19ad41fdc0677e0c307fcd500e6722f52e87c182`; no worktree or remote mutation.
- `inputs/checker/check.sh`: original official checker at that observed pin, when its partial Git read completes successfully.

## Integrating a concrete target

1. Freeze a deconflicted target, worker branch, packet directory and current upstream commit. The observation `19ad41fdc0677e0c307fcd500e6722f52e87c182` is not a promise that upstream has stopped changing.
2. Place this driver at `<packet>/verify.py`, the archived installer at `<packet>/inputs/runtime/elan-init.sh`, and exact candidate Lean bytes at `<packet>/inputs/proofs/<target>.lean`. Preserve all relevant authorship.
3. Create `<packet>/request.json` from the template. Replace `target_id`, `proof_sha256`, exact byte count and Git blob, immutable `checker_commit`, packet path, and workflow path. Set every `expected_lint` identity field from the exact official target and current lint schema. `expected_lint.ok = true` is an expectation to verify, not a claimed local lint result. Use actual JSON null for an absent prerequisite. Include `skipAxiomsOf`, `placeholders` and `hypotheses` if and only if the official lint result requires them.
4. Recompute all 11 trusted checker and policy blob IDs at the chosen checker commit. Never reuse old blob IDs merely because the names match. The runtime requires the complete exact inventory in `verify.py:TRUSTED_PATHS` and validates it against Git and file bytes before and after checking.
5. Archive every canonical prerequisite in the packet and add an `inputs` entry with `origin: canonical`, its official `path`, relative `input_path`, byte count, SHA-256 and exact equal `git_blob`/`canonical_blob_at_pin`. Candidate origin must have `canonical_blob_at_pin: null`. The checker rejects a target that already has a canonical proof at the pin.
6. Fill `workflow.yml.template`. Use a new unique workflow path and exact owned branch. Replace `__CANONICAL_SPARSE_PATHS__` with correctly indented exact canonical prerequisites (or remove the placeholder line if none). Keep repository/ref conditions, read-only token permissions, immutable checkout action commits, pinned checker/runtime refs, and persist-credentials false. Existing workflows remain unchanged.
7. Validate that no template tokens remain. Push substantive candidate/request/workflow changes together to the owned branch. This push is the trigger. The original successful workflow has no workflow_dispatch; opening its Actions page alone cannot run a new request.
8. Read the run for the exact evidence commit, then download its results artifact. Successful workflow status alone is insufficient: preserve raw `verdict.json`, `result.json`, exact proof bytes, command/stdout/stderr/exit records, runtime identity, input inventories, and SHA256SUMS. Only `result.json` with `official_checked: true` plus an accepted raw official verdict establishes the requested check.
9. Reconcile the current canonical target and checker input identities before publishing. A hosted check is not an upstream merge. Root handles claims, publisher handoff, PR creation and merge verification.

## What the unmodified driver checks

The driver validates immutable repository commits, exact evidence SHA, canonical prerequisites and module-name collisions; compares every archived/staged source digest; runs `python3 -I tools/lint.py <proof> data/catalog.json`; then runs `bash tools/check.sh <proof> <absolute verdict.json>`. It sets only `OMA_FC` among OMA variables, uses the pinned Formal Conjectures environment, and confirms package commits and compiler identity. It preserves the official verdict and accepts only an exit-zero accepted verdict with the expected target identity and final nonce-bound axiom report confined to `propext`, `Classical.choice` and `Quot.sound`. It rechecks sources and runtime identities afterward.

The current pinned runtime is Lean `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Full dependency pins are in the request template and archived manifest.

## Local capability observation

Ordinary HTTPS Git reads work. No Lean/Lake/elan or standard Mathlib cache was found. The permitted workspace volume had approximately 392 MiB free, so a local multi-gigabyte runtime installation was not attempted. Existing proof workflows in math-work establish a credible remote checking route. No other user's files were deleted, no privileges were escalated, and no remote repository was changed by this environment investigation.
