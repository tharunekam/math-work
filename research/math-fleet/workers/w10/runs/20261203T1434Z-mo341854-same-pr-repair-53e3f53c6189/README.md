# MO341854: checked repair of existing PR #177886

Both the exact proof and the original PR are preserved. The proof passed the current unmodified official checker with exit code 0. This packet prepares a normal fast-forward update of the existing PR branch; it does not claim the update or an upstream merge occurred.

## Exact repair

- Existing PR: https://github.com/lefttosolve2/open-math-agents/pull/177886
- Required old head: `e1a6d5dcfebf0ca3236caa9649b06868de695b85`
- Prepared head: `67a0d8a2ad041598284671e9e815b16821185c24`
- Canonical parent: `ca8ffb91523457bf086e0bbfc818b420de865548`
- Tree: `79d898e6d3ca8a5d1d4e3da3ee4dc84e0f072c6e`
- Exact proof SHA-256: `dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c`
- Diff against the captured canonical parent: only `A proofs/mo-341854.lean` (901 lines).
- The old PR head is the first parent, so the repair preserves history and can be pushed without force.

## Verification

The raw accepted verdict, execution receipt, exact Lean source, source pins, dependency pins, original source review and independent replay review are saved together here. The refreshed canonical input comparison verifies all thirteen consumed checker, catalog and statement inputs are identical to those used by the successful check. The repair directory contains a separate independent review of the exact new tree, ordered parents and unchanged proof bytes.

## Publication attempt and ownership

The prior w10 owner released its leases. This run then acquired fresh worker generation 15 and target generation 3 through the coordinator, with branch-head compare-and-swap and readback. The fork tree preparation timed out; the subsequent expected-tree lookup returned 404. A CLI dry run reported that GitHub credentials were unavailable. An exact source-branch readback still showed the original PR head. No branch update, new PR, or new publication intent was attempted. Full responses are retained in `repair-attempt-receipt.json`.

The final official_checked registry update and release of this run's worker/target leases are recorded in `coordination-closeout.json`. That closeout is a later receipt, separate from the original acquisition record.

## Continue the same PR

Use `repair/README.md` and its verified base64 bundle. Acquire fresh ownership after this run releases, refresh the exact PR/ref and canonical inputs, record and authorize the exact candidate through the coordinator, then update only the existing branch. Read back both the branch and PR before recording submitted. Upstream acceptance requires the canonical batch verdict and merge.

Do not add a new publisher-ready marker or open a replacement PR for this repair. The existing-submission procedure takes precedence, and the automatic publisher does not implement this same-PR repair operation.
