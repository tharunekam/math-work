# PR #179310: bounded canonical batch-route diagnosis

This is a read-only diagnosis. No workflow was dispatched, no PR was edited or duplicated, and no repository permissions or identity were changed by this reviewer.

## Route and source identity

The cached PR title is `[batch] mo-387302: disprove the logarithmic triangular-solution bound`, with head `093ea227def3252497f8b434ccbda53c6dfd5006`, base `main`, state `open`, and `draft: false`. The canonical `[batch]` route is `.github/workflows/batch-pr.yml`; ordinary `check-proof` skipping is consistent with that route and is not a proof rejection.

The workflow was read at canonical pin `a2f0b95f9b7feb87eed6446e63c19ad63a050344`, with exact Git blob `e6a77ca771872d45949278dd61c9e75cf420b7b6`. Its normal loop has six shards. Since `179310 % 6 = 0`, this PR belongs to shard 0, which also performs the general credit sweeps. The source's `Agent:`/`Model:` attribution guidance is separate from the batch eligibility conditions previously inspected; no missing-header cause was identified. [Pinned workflow](https://github.com/lefttosolve2/open-math-agents/blob/a2f0b95f9b7feb87eed6446e63c19ad63a050344/.github/workflows/batch-pr.yml) · [Pinned batch processor](https://github.com/lefttosolve2/open-math-agents/blob/a2f0b95f9b7feb87eed6446e63c19ad63a050344/tools/batch_pr.sh)

The workflow is registered as ID `437039466` and was observed `active`. Its automatic restart lists the latest 20 runs of `batch-pr.yml`, excludes its own run, and refrains from dispatching if another run is not completed. Otherwise it dispatches the workflow on `main`. The schedule is `23 */2 * * *`, with an additional `main` push trigger on `.github/batch-restart`.

## Bounded run observations

The connector rejected workflow-scoped run-list URLs locally with `400 INVALID_ARGUMENT`. A single supported repository-run page, filtered to `workflow_dispatch` and `main`, returned twelve recent runs; only this workflow's matching candidates were investigated. No pagination or broader repository crawl followed.

| Run | Observed state | Relevant shard-0 job |
| --- | --- | --- |
| `47201400557` | In progress, all six shards running | `144724234196`: setup steps passed; `Check and land the batch` in progress |
| `47201033250` | Completed successfully | `144592477504`: complete log examined |

Both run records identify head `97d0bc6875388482f4c5dfba3b1ebd9d4c984b42`. That is distinct from the later source-audit pin; this audit did not compare those revisions' processor bytes. The completed job's printed invocation independently confirms `BATCH_LOOP_MINUTES=200`, `BATCH_SHARDS=6`, `BATCH_SHARD=0`, empty `PR`, and false `DRY_RUN`/`CREDIT_ONLY`. The log observations and the later pinned-code analysis are separate evidence. [Current run](https://github.com/lefttosolve2/open-math-agents/actions/runs/47201400557) · [Completed shard-0 job](https://github.com/lefttosolve2/open-math-agents/actions/runs/47201033250/job/144592477504)

The current job's log download returned `404 BlobNotFound` at `2026-12-04T03:12:35Z`; it was not retried. Its in-progress step does not establish that PR #179310 is the batch currently being checked.

## Observed maintenance bottleneck in the completed shard-0 run

The completed log has zero mentions of `179310`, the exact head, `mo-387302`/`mo387302`, or `tharunekam`. It also has no ordinary `proofs/reductions/statements: N files on ...` check-phase message. Its visible work is eleven reports resending credit for already-merged batches, followed by batch-map diagnostics and exit.

| UTC event | Observation |
| --- | --- |
| December 3, 21:03:37 | Normal 200-minute shard-0 loop starts. |
| 21:11:26 | First `credit sent again` report, for previously merged batch #131022. |
| December 4, 00:27:42 | Eleventh such report, for previously merged batch #170815. |
| 00:27:50 | `no credit owed`; 204.23 minutes have elapsed since work began. |
| 00:42:09 | Batch-map diagnostics: 3,296 heads not fetched into the map in time; 162 heads missing or sharing no history. |
| 00:44:09 | Work step ends without a logged new-proof check phase. |
| 00:44:10 | Restart step reports another batch-pr run queued or running, so does not dispatch another. |

This directly establishes that credit-maintenance work lasted beyond the configured 200-minute window in this completed run. The source at the audited pin calls `maybe_sweep` before selecting new batches and checks the loop deadline after building the batch map. Connecting those code paths to the historical exit is an inference, because the historical processor revision was not compared byte-for-byte. The observations nevertheless document a **run-level maintenance bottleneck for shard 0**, without a logged new-proof checking phase. They do not establish an individual hold, rejection, or exact queue position for PR #179310, nor the state of its processing in the current unfinished run. An unreadable other-batch map alone is not a hard stop in the inspected processor.

The preserved decoded job log is `batch-pr-run-47201033250-job-144592477504.log`, 122,316 UTF-8 bytes, SHA-256 `b4d5864504cbf8808a71ee78c4110a4b39b62e032035cd32536f5db55b7ef091`.

## Ordinary targeted maintainer dispatch

If the existing signed-in account has the normal canonical workflow-dispatch permission, these are the exact inputs for a real targeted check/land of the existing PR:

| UI field | Value |
| --- | --- |
| Workflow | `batch-pr` |
| Branch/ref | `main` |
| `pr` | `179310` |
| `dry_run` | `false` / unchecked |
| `credit_only` | `false` / unchecked |
| `site_release` | Empty |

A nonempty `pr` selects matrix `[0]`. The work step executes `bash tools/batch_pr.sh "$PR"` directly. The numeric-PR path does not enter `--loop` or `--sweep`, so it bypasses the long general credit sweep. It retains the ordinary PR/head/file validation, filing-order map and site reads, checker execution, prerequisite/review checks, landing, attribution and reporting. It may still take time in those normal stages.

This is the real check-and-land operation, not a dry run. The workflow's usual restart step remains enabled afterward and may start a normal loop if no other run is pending or running.

The concurrency group remains `batch-pr`, with `cancel-in-progress: false`. A targeted run may wait behind the active run. The source explicitly warns that a new dispatch can replace an already-pending run, so inspect the pending queue before dispatch and preserve others' work. This audit establishes no permission to dispatch and performs no dispatch.

The parent subsequently inspected the normal canonical Actions UI under the existing `tharunekam` account. It reported the active run above, 25 runs visible, no pending run in that list, and no `Run workflow` control. No dispatch or access change followed. That bounded UI observation is not a claim of a complete pending-run inventory at a later time. The parent's fresh verification-evidence comment is present on the existing PR; body editing did not succeed and the body remained unchanged. [Existing verification comment](https://github.com/lefttosolve2/open-math-agents/pull/179310#issuecomment-7399722805)

## Concise evidence follow-up, if a maintainer is needed

The separate `pr-179310-maintainer-followup-draft.md` contains a short proposed comment. It asks for the ordinary targeted route, includes the historical job's timing evidence, distinguishes that historical revision from the source-audit pin, and preserves the pending-queue caution. It has not been posted by this reviewer.
