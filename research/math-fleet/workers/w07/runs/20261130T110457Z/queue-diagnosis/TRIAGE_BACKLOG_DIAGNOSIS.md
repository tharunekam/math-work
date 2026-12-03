# Bounded diagnosis of the two active backlog runs

At **11:49:54 UTC on 2026-11-30**, both named runs were allocated and running the repository's long-lived merger loop. Their duration is consistent with its explicit polling/standby design. **These reads do not establish the cause of w07's runner queue or an exhausted account quota.**

| Run | Trigger and event head | Job start | Active step |
|---|---|---|---|
| [46408674897](https://github.com/tharunekam/open-math-agents/actions/runs/46408674897) | workflow_dispatch; `0359fcdc807047ee0eda3b5c83418506e3ac8874` | 11:22:22 UTC | “Verdicts and backlog, in a loop”, since 11:22:48 |
| [46368792654](https://github.com/tharunekam/open-math-agents/actions/runs/46368792654) | schedule; `5f6ad4f06bff89441b747a758069a716ffaac40e` | 06:46:53 UTC | “Verdicts and backlog, in a loop”, since 06:47:18 |

Both jobs had completed setup and checkout successfully, were still `in_progress`, and used `ubuntu-latest`.

## What the exact definitions show

The two event-head versions are identical:

- `.github/workflows/backlog.yml`: blob `b91ef307706baf934a02872bbece170477037015`, SHA256 `bd382fdd54c8cb7d3f927df48825a90bcc843cbf711eb171bd757269fad3a933`.
- `tools/merger_loop.sh`: blob `888bbf01839f457008cdadf90c31e6bbc30fb261`, SHA256 `8931dd48f1a6edd314b91c8ce6668362aab724793418ad8abc6cd1f683490e60`.

The workflow intentionally omits a concurrency group, permits a 355-minute job, and invokes the merger service. Its loop normally lasts 340 minutes, polls finished proof checks and backlog work, and can start a successor before its predecessor finishes. If the predecessor has no more than 75 minutes remaining under the standby calculation, the successor waits in 60-second intervals rather than immediately exiting. Job-start accounting caps the normal deadline, including standby time.

The 11:22 successor timing falls inside that designed standby window for the 06:46 predecessor. This supports an **intentional standby explanation**, but the live internal branch was not read from logs. The older job may be processing bookkeeping or waiting between API/polling operations; metadata alone does not distinguish those states.

## Capacity conclusion and limits

The two jobs have actually started, so they plausibly occupy two runner allocations even while waiting. That is a concrete occupancy mechanism. It does **not** prove that two jobs exhaust the available quota, that either job is faulty, or that they are the reason w07 has not started. The workflow comment's slot-count statement was not treated as a current account-capacity fact.

There is an additional provenance limit: checkout uses moving `main`, and the loop can refresh/re-execute updated source. Exact event-head definitions establish the inspected design, not a continuously attested live revision.

Only these two runs, their job metadata and the two exact referenced source files were read. No broad queue scan, job-log download, account/admin query, unrelated repository access, cancellation, rerun or modification was performed. No secret values were read or recorded. The bounded diagnosis is complete; no extra polling is needed for these two runs.
