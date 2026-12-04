# Recover prerequisite-rejected Green14 submissions

This repair restores a checked reduction tree to the publication queue one canonical level at a time. It does not change any Lean source or claim a new canonical solution.

## Observed failure

The signed submission [7719e93de7a058b756cf5aac](https://lefttosolve.com/api/submissions/7719e93de7a058b756cf5aac) contained 76 files. The December 4 audit found two landed files, one unrelated queued file, and 73 terminal prerequisite rejections: 18 nested reductions with unknown targets and 55 proof steps whose immediate reductions had not landed. The publisher recorded all these receipts as historical and never considered the rejected bytes again.

Receipts [11232](https://lefttosolve.com/r/11232), [11236](https://lefttosolve.com/r/11236), and [11249](https://lefttosolve.com/r/11249) are the first three eligible reductions in the observed snapshot. Their common parent subsequently landed at [93b0799e1349ac590553ead7944d54a4080461fc](https://github.com/lefttosolve2/open-math-agents/commit/93b0799e1349ac590553ead7944d54a4080461fc), receipt [11250](https://lefttosolve.com/r/11250).

The [evidence directory](evidence/) preserves the live observations, official intake contract, the complete original inventory, and a transparency-chain identity check. The [retry manifest](../../verification/oma-publication/dependency-retries.json) binds each of the 73 files to its exact source, accepted archived verdict, original signed receipt, registered target, and immediate prerequisite.

## Recovery behavior

The original batch remains retired. All 76 original path/blob pairs remain suppressed in ordinary publishing, including on a fresh installation without a signed-submission journal. A prepared mixed batch cannot send one of these bindings through the GitHub fallback. Its existing open PR remains covered; otherwise its unrelated files can return to normal fresh checking.

A recovery child is eligible only when its current public receipt confirms the exact terminal dependency failure and its exact parent blob already exists on canonical main. The child must still be absent. Both ownership registries, all of this account's open PRs including tracked batches, earlier competing PRs, signed receipts, and checker-input freshness are checked.

Every eligible child is rechecked by the unmodified official checker. Canonical prerequisites, owners, filing priority, and the live intake mode are refreshed after checking. Parents accepted only in the local checking worktree do not make a child eligible.

The signed journal is written before POST. An ambiguous send retains the ordinary reconciliation guard. A later confirmed receipt for the same bytes, or either permanent duplicate intake outcome, consumes this retry. Temporary intake refusals do not impersonate a successful filing. A failure confined to this recovery queue is recorded without stopping unrelated publication work.

## Verification

The final combined regression run passed **37 tests** at source commit [07db1df80a96513b94f6ec7e57fb936b81066998](https://github.com/tharunekam/math-work/commit/07db1df80a96513b94f6ec7e57fb936b81066998): [workflow 47404095603](https://github.com/tharunekam/math-work/actions/runs/47404095603), job 145289925726. The suite includes all 73 actual archived source and verdict bindings, restart and duplicate handling, a parent present only in a local pair, late filing conflicts, tracked open PRs, a cached mixed batch, and an unavailable recovery provider.

Two delegated reviewers independently examined the code and tests under the same repository account. Their review is recorded in [verification.json](verification.json). These are code and publication-decision tests; provider writes are mocked.

A separate [official Lean checker run](https://github.com/tharunekam/math-work/actions/runs/47403552628) checks the three first reductions individually against pinned canonical commit `73dd523b64377657f4bfec945569d635342cb89c`. The run succeeded: all three exact reductions passed with only `propext`. [Raw verdicts and ready packets](PUBLICATION.md) are preserved. No new canonical child merge is confirmed.

## CLI deployment and publication handoff

The installed macOS publisher is a copy of `tools/oma_publish.py`. A repository merge alone does not update that executable.

On the authorized publisher host, update a clean `math-work` checkout to the merge containing this repair. Run the existing publisher installation command with its existing checkout, runtime, state-directory, and public-key arguments preserved:

```sh
python3 tools/oma_publish.py --install
python3 tools/oma_publish.py --dry-run
python3 tools/oma_publish.py --status
```

If the existing installation uses explicit arguments, retain them on each command. Do not replace the user's configured signing key or discard the existing state directory. The dry run should expose `dependency_recovery` and the eligible count; the normal publisher performs fresh checks and signs only eligible children.

After each signed send, preserve the public receipt and track it until the exact bytes are on canonical main. Only then advance to newly eligible descendants. The original source and checked verdicts stay in the recovery archive. Do not resend the old 76-file batch, count a research-repository merge as a canonical proof merge, or erase old receipts to make a file eligible.
