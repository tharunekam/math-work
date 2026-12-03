# One newly checked Green14 leaf: five-file handoff

This packet contains exactly five unchanged Lean source files: the freshly accepted known substep and its four archived prerequisite reductions. The `allowlist.txt` lists submission paths in dependency order. `manifest.json` binds each source, prerequisite, original receipt and current verification pin.

The leaf was freshly accepted in math-work Actions run **47052755983**. The four reductions have historical accepted receipts and four new static-lint successes preserved in `lint/`. Each reduction still needs its own current official submission check: imported-module compilation uses different options and does not independently audit its `main` declaration. The separate prerequisite-check workflow will record those four verdicts; no Lean execution was repeated while building this handoff.

All four reductions already belong to the original 54-file batch. A publisher must reconcile current canonical paths and the existing batch/PR, retain identical dependencies only once, and add the newly checked proof once. This packet therefore adds **one unique proof** to that batch. It is separate from the five-proof recovery supplement.

`publisher-pr-title.txt` and `publisher-pr-body.md` are prepared drafts. Update their per-reduction verification statement from actual receipts before publication. No PR or merge is claimed here. The filing-order endpoint returned HTTP 403; the unchanged official publisher treats that unavailable service as advisory, while duplicate reconciliation still applies.

The existing four canonical ancestors are listed with exact hashes in the manifest and are not additional submission files. The successful receipt, its original logs and complete runtime identity remain unchanged under `../hosted-check/47052755983/`.
