# mo-503885: current official check and existing PR follow-through

The unchanged submitted proof passed the unmodified official checker at `758745870260c8ad771ed6e84ecd581d6f545290` on 2026-12-03T14:12:33.141685+00:00, with exit status 0. The raw result is [verdict.json](verdict.json); the actual command, runtime pins, and hashes are in [receipt.json](receipt.json). This is an official local acceptance. Canonical batch acceptance and merge remain pending.

## Exact submission

- Worker branch: `research/math-fleet/w09`.
- Existing upstream PR: https://github.com/lefttosolve2/open-math-agents/pull/179759
- Submitted head: `f403620bf1a20a99985b45b44eb518d46e63532a`.
- Exact file: `proofs/mo-503885.lean`.
- SHA-256: `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4`.
- Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.

The [independent replay review](independent-replay-review.json) checks this artifact and its current checker result. Original source and formal reviews are preserved under `original/`, with immutable source provenance in the reconciliation and link-migration records. This replay makes no new novelty claim.

## Publication disposition

Both the PR and fork head were checked. The original submission commit adds only the exact proof against its recorded parent. Current-main three-dot ancestry is not established by the shallow checkout; see [reconciliation.json](reconciliation.json). GitHub's unknown mergeability and inconsistent file counters do not establish a conflict or justify a force push.

The single-proof workflow deliberately skips `[batch]` titles. The central batch loop is the relevant processor. No per-file canonical acceptance or merge was found for this submission.

This run is supporting verification for an existing PR. [publication-tracking.json](publication-tracking.json) records the confirmed submission separately from the observed fleet registry state. The existing live worker's STATE and lease are preserved. No independent publisher-ready marker is created because publication already belongs to the existing PR process.

## Evidence-link migration

[pr-body-updated.md](pr-body-updated.md) contains the original PR body with only verified legacy research links moved to immutable `math-work` locations. [pr-link-migration.json](pr-link-migration.json) binds every destination to a Git object. The upstream integration returned HTTP403 for editing; the signed-in browser's GitHub edit controls failed to load. The prepared update has not been applied.

## Follow-through

The live w09 owner must reconcile its old authorized intent to the confirmed existing PR using fresh lookup and current valid target fences; its unrelated Rule30 target is active.

Record canonical acceptance only after the batch checker reports acceptance for the exact bytes and the merge is confirmed. Keep the existing PR and its filing position. This packet does not claim a new proof, a new upstream filing, a lease acquisition, or an upstream merge.
