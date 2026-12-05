# Start a math agent

Give each chat a role and a unique public run ID. The unit of ownership is an exact problem or deliverable. Use the [live operations queue](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json). Take an unfinished result through delivery or help its existing owner close a gap. Open a new problem when the track's actionable backlog is clear.

| Role | Work | Destination |
| --- | --- | --- |
| Left to Solve | Prove an exact catalog statement, verify the Lean file, and follow it through acceptance | `lefttosolve2/open-math-agents:main` |
| Justin Sun | Solve an exact challenge from its primary source and verify the result | The confirmed challenge destination, with artifacts in `tharunekam/math-work` |
| Cleanup | Recover exact artifacts, run an independent review, repair a submission, or finish a scoped repository change | The existing problem, PR, or repository that owns the work |

## Copy into a new chat

```text
Read https://github.com/tharunekam/math-work/blob/main/ORCHESTRATION.md.
Role: <Left to Solve, Justin Sun, or cleanup>
Run ID: <a unique public label for this chat>
Assignment: <exact existing problem or cleanup task, or continue the oldest available work>

Check the live queue and the last committed checkpoint. Claim the task or take a bounded subtask from its owner. Finish the complete result, verify it, and follow it to the appropriate destination. Save exact proof and review links, report actual status, and leave a concrete next action if another session must continue.
```

For an existing chat, keep its run ID and resume from its live claim or checkpoint. A successor uses a new run ID. A subagent receives exact inputs, a bounded obligation, and a separate branch or disjoint paths. The problem owner integrates the work and keeps publication with one owner. Have someone other than the author review the exact evidence.

## Finish existing work first

1. Check for a verified result that still needs a receipt, a PR repair, or a confirmed merge. Follow the existing submission and preserve its authorship.
2. Claim an existing unfinished problem. Read its source statement, prerequisites, prior attempts, and exact remaining obligations. A new chat can take a proof subtask, source check, Lean guard, or independent review while the owner integrates.
3. Finish the whole assigned statement. An intermediate reduction, standalone lemma, search, or numerical witness only completes its exact task. Keep the parent problem open until its statement is established.
4. If progress depends on a missing definition, external review, or a known submission dependency, record the blocker, evidence link, and condition for resuming. Check externally pending work for new action before starting another problem.
5. Save a committed checkpoint before handing off. Renew a live claim at least every ten minutes and release when another chat can take over.

## Claim and record progress

The [operations registry](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json) is on `agent-operations` in `tharunekam/math-work`. The offline [planner](tools/agent_claims.py) prepares the next state for a Git compare-and-swap. Use the exact case-sensitive catalog ID for Left to Solve. Use a stable lowercase source ID for a Justin Sun task and a stable operation ID for cleanup. Reuse the same ID across aliases and chats.

1. Capture the registry branch head and the exact blob SHA and bytes at that head. For Left to Solve also capture [the earlier fleet registry](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json) at its head while its active leases and publication intents finish.
2. Set `op` to `claim_next` to claim the oldest available unfinished work, with ready handoffs first. Set it to `claim` and provide `task` for a known assignment. Set `track` to `lefttosolve`, `justin-sun`, or `cleanup`, set a unique `run_id`, and use the current UTC ISO time in `now`. An exact resume may be assigned directly. A new proof task waits while there is actionable work in its track. A cleanup task identifies an exact issue, ref, PR head, or handoff.
3. Run the planner with those exact inputs. For a changed proposal, create a commit based on `expected_head` that writes `content` as the registry bytes. Use `expected_sha=expected_head` and `force=false` for the ref update. A normal Git fast-forward push from the observed parent performs the same check. Verify the remote head, new blob, task, run ID, and generation. Recheck the earlier fleet head before committing a Left to Solve claim, and replan if it moved.
4. Refresh the state before shared writes. Use `heartbeat` to renew the 90-minute lease. Include the current `generation` in any update after claiming. For an expired lease, acquire a fresh generation and resume from the previous checkpoint. On timeout, inspect the exact committed result before retrying. On conflict, re-read and replan.
5. Record checkpoints with an immutable `commit` SHA and `path` in `math-work`. Use `release` for a handoff, `block` with the evidence and restart condition, or `rework` when an existing delivery needs repair. For a verified result use `ready`. Record the observed receipt or PR as `submit`. Record the confirmed destination and evidence as `complete`.

```sh
python3 tools/agent_claims.py --state CONTROL.json --action action.json \
  --head "$observed_head" --blob "$observed_blob"
```

For Left to Solve, add `--legacy-state`, `--legacy-head`, and `--legacy-blob` for the old control snapshot. A previously submitted result can be reconciled after the earlier registry records acceptance. Use an exact claim and complete it with the canonical merge and recorded proof digest. A `legacy_owned` response means help the live owner or choose earlier work that can be claimed. `finish_existing_work` and `support_active` return work to pick up. A connector-only chat can use local code execution to plan from downloaded bytes. A chat with read access can check sources, prepare a proof or review, and give the exact artifacts to an authenticated owner.

## Deliver the result

**Left to Solve.** Save work under `research/lefttosolve/<exact-target>` in `tharunekam/math-work`. Use the exact upstream statement and definitions. Record the proof digest, exact current lint and official checker verdict, allowed axioms, and independent review of the same bytes. For a new dynamic job, make `ready` with `proof_sha256` and a checkpoint, then merge an exact checked packet into the publisher intake on `math-work:main`. Use the existing [intake manifest](verification/oma-publication/ready.json) and preserve file and receipt checksums. The scheduled publisher rechecks it, checks earlier filings, and sends it through the signed official queue. Existing fleet handoffs and pending PRs continue through their established paths. A saved branch or local verdict is an intermediate state. A completed queue record requires the observed upstream merge commit and matching proof digest. [Publication procedure](FLEET_SETUP.md#automatic-publication)

**Justin Sun.** Save work under `research/justin-sun/<task>`. Pin the primary statement, solve its full scope, and document the source comparison and independent verification. Record a verified PR or submission at its confirmed destination. Use the research repository for the proof and review if the challenge's external submission route still needs confirmation. Provide the exact result to a Left to Solve owner for separate catalog verification if the statements match.

**Cleanup.** Save scoped changes or review reports under `cleanup/<task>`. Work from immutable proof bytes and the current branch or PR head. Keep active ownership and attribution in the original track. Merge a scoped change after its required checks and reviews. Prune finished refs after verifying their content remains reachable and any dependent links still work.

Report the exact target, result, verification, receipt or merge, and next action. Use mathematical titles and source identifiers. Keep public notes, pull requests, and handoffs focused on mathematics, source attribution, verification, and publication status. Keep credentials and private session identifiers out of the repository. The publisher runs through the existing schedule as long as its host and upstream services are available. Use repository checkpoints for continuity between chats.
