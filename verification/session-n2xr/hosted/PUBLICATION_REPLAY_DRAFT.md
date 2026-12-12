# Exact clean-submission replay draft

Session: `sess-20261211-2304-n2xr`.

This packet is inactive. It does not modify the active workflow, `check.py`, candidate manifest, running V5 job, submission branch, or PR. Activate only after the complete candidate is accepted, publishing ownership is recorded, and the actual one-file fork commit exists.

## Files and concise changes

- `erdos64-parent-n2xr-publication-draft.yml`: proposed replacement for `.github/workflows/erdos64-parent-n2xr.yml`. It reads three optional manifest fields, chooses the exact fork checkout when present, and validates that checkout instead of manufacturing another commit. The workflow points to the separate draft driver below.
- `check-publication-replay-draft.py`: original stock-check driver plus before/after live commit, tree, source, artifact, and canonical-tool binding. Existing Lean commands, fallback prebuild, environment, pin checks, acceptance assertions and full-stream recording remain in place.
- `publication-replay-draft.patch`: reviewable unified changes to the active workflow and the separate driver path. It has not been applied.
- `test-publication-binding-draft.py`, `publication-binding-test-receipt.json`, and `publication-replay-draft-validation.json`: local fixture validation and exact draft hashes. These establish harness behavior, not Lean acceptance.

## Optional manifest fields

Supply all three together:

```json
{
  "submission_repository": "tharunekam/open-math-agents",
  "submission_commit": "<exact 40-character clean fork commit>",
  "expected_clean_tree": "<exact 40-character tree of that commit>"
}
```

The existing fields remain required, including `upstream_base`, candidate path, candidate SHA-256, candidate Git blob, candidate byte count, target, expected import blob, and Lean/Formal Conjectures/Mathlib pins. Both workflow inputs and driver reject partial replay fields. The repository is restricted to the authorized submission fork.

When the three fields are absent, the original temporary-commit verification path runs. Its staging statements are AST-identical to the active workflow. The explicit checkout depth remains 1 in that mode, matching the checkout action's previous default.

## Replay invariants

The checker directory is checked out at `submission_commit`, with fetch depth 2 so its direct canonical parent is available. Replay requires exactly one parent equal to `upstream_base`, the exact `expected_clean_tree`, absence of the target proof at base, and precisely one added regular file at the expected proof path. The proof's Git blob, SHA-256, length, and bytes must match the accepted candidate evidence. The proof is materialized from that Git commit; replay neither creates a replacement commit nor changes HEAD.

The complete `tools` Git tree and `data/catalog.json` blob must match the canonical parent. The entire tracked tools/catalog worktree is checked against that parent; the existing individually hashed checker/guard/stager inputs also bind directly to the canonical parent in replay mode.

Before and after the stock checker, the driver independently repeats the live HEAD/tree/sole-parent/one-file/source checks. It verifies `tested-commit`, `tested-tree`, `proof-blob`, and `submission.lean` against the live checkout and requires equal before/after bindings. The final receipt's `tested_commit` is the actual fork head, and `tested_tree` is the checked manifest tree. New before/after submission-binding JSON joins the existing complete artifact and checksum inventory.

## Validation performed

The YAML and all embedded Python blocks parse. Thirteen local binding checks passed: valid clean commit; depth-two sparse checkout with proof materialization; extra committed file; two-parent commit; dirty tracked canonical tool; dirty proof; stale tested-commit artifact; wrong tree; wrong blob; wrong source SHA; wrong repository; partial replay fields; and unchanged initial-mode bypass.

Formal checkout, pinned Lean archive installation, Mathlib cache/pin verification, swap setup, checksum binding, archive steps, job timeout, and existing stock-check/prebuild command sequences are unchanged. The active workflow and driver hashes in `publication-replay-draft-validation.json` match the files read before drafting.

## Activation and review points

After the parent proof passes and publishing is claimed, create the clean fork commit directly over the chosen canonical base and record its real commit/tree IDs. Refresh source and prerequisite identities against that base, then activate the draft workflow/driver and all three manifest fields in the same evidence checkpoint. Do not substitute the preliminary synthetic tested commit for the real fork head.

The second hosted run must actually complete with the ordinary accepted stock verdict and exact theorem guard. Its receipt must name the fork commit/tree intended for the PR. Refresh canonical coverage and filing priority immediately before creating the PR. This draft does not dispatch or waive that run.

The local fixture checks exercise the Git binding and sparse/depth behavior only. Actual dependency checkout, Lean compilation, runner capacity, full checker acceptance, and final artifact authentication remain the hosted replay's responsibility.
