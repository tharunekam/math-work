# Runner queue: bounded read-only finding

**The two backlog jobs are an intentional handover overlap, and the evidence does not justify cancelling the older job as stale.** Two distinct GitHub-hosted runners are allocated. A267's verifier is queued. The account's actual concurrency ceiling and the cause of that queue remain unobserved.

## Observed runtime state

The repository's fresh in-progress listing contains exactly these two runs:

| Run / job | Actual job start | Runner | Current step |
|---|---|---|---|
| 46368792654 / 141680564195 | 06:46:53 UTC | GitHub Actions 1000013368 | Verdicts and backlog, in a loop |
| 46408674897 / 141813558081 | 11:22:22 UTC | GitHub Actions 1000013996 | Verdicts and backlog, in a loop |

Both use `ubuntu-latest`. A267 run 46409554062, head 95cd0a5e3a8840e811aaa9efec960f58e4f335ab, has verify job 141816590933 queued with no started steps. These observations establish allocation and queueing, not an account-wide two-runner cap. The workflow's comment mentioning 20 slots is not verified account configuration. Its internal 16 review slots refer to subprocesses inside a merger job, not Actions runners.

The connector's actual log-download requests for both running jobs returned HTTP404 `BlobNotFound`; live job-log contents were unavailable. No alternate log endpoint was used. The exact run-attempt job collection supplied the actual runner assignments and step times.

## Source explains the overlap

The old run's commit 5f6ad4f06bff89441b747a758069a716ffaac40e and current main 0359fcdc807047ee0eda3b5c83418506e3ac8874 contain identical workflow and merger-loop bytes: blobs `b91ef307706baf934a02872bbece170477037015` and `888bbf01839f457008cdadf90c31e6bbc30fb261`.

The workflow intentionally has no concurrency group, schedules every 20 minutes, and permits an early successor to wait. The script normally runs for 20,400 seconds and asks for a successor during its last 65 minutes. A newer run exits when an older merger has more than 75 minutes left; otherwise it sleeps on standby until the older run disappears.

At the new job's loop-step start, the script's standby calculation gives 4,142 seconds left, below its 4,500-second threshold. Its bot-triggered dispatch and timing therefore match the intended successor path. **The newer job being on standby is an inference from exact source and metadata; it is not an observed log message.** The older job's nominal loop deadline is about 12:26:53 UTC and its configured 355-minute job timeout about 12:41:53 UTC. These are calculated expectations, not completion observations. The old workflow version is not stale relative to current main.

## Separate concrete merger blockage

The repository's actual `merger-state` checkpoint at commit b519171ca2044ee524d4b16ffe013426e6d5e48a was saved at 11:59:12 UTC. Its preserved status log repeatedly reports:

> review admission deferred: unable to save the queue row

It also records queue 1,070, busy 0/16, approximately 4,850 remaining core API requests and 5,000 GraphQL requests. This supports a merger queue-admission fault; it does not prove that the fault causes Actions to leave the proof verifier unassigned. The checkpoint does not bind its writer to a specific job ID, so it is not conclusively attributed to either run.

An existing same-repository PR #128 is titled “Fix malformed merger queue rows that stall verified proofs” and changes only `tools/merger_loop.sh` and `tools/merger_order.sh` at the observed head 6f32bbef384232d86ad5c9c05c4948ec5c81270d. Its title and file list make it the concrete follow-up for that status error. Its patch and validation were not reviewed in this bounded task, and no merge recommendation is made here.

## Cancellation and supported next action

A hard cancellation is not shown to preserve all in-flight merger state. The inspected main loop drains workers and saves state on its normal exit. It does not itself install a top-level signal handler that guarantees that same sequence during cancellation; sourced helpers were not exhaustively audited. The existing `tools/merger_takeover` mechanism is the source-defined route for a graceful handover: it causes the active loop to break and execute the normal drain/checkpoint path. Its current marker dates from November 28 and requests no new handover for these runs.

The present instruction explicitly authorizes read-only investigation and forbids cancellation or mutation. The inspected repository source explains the overlapping design; it provides no standing instruction to cancel an older in-window run. The supported immediate decision is to leave this intentional overlap in place, retain the queued verification evidence, and observe the normal handover. A later operational fix should address a demonstrated bottleneck, with actual capacity evidence if changing runner allocation, or independent review of the existing queue-row repair if addressing the logged merger fault.

No job was cancelled, no workflow/control/ref was changed, and no account-cap assertion was made. Exact snapshots, source files and checkpoint text are bound by `SHA256SUMS.json`.
