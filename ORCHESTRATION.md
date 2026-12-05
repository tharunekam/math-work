# Start a math agent

Give each chat a role and a unique public run ID. Use the [live operations queue](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json) to resume the oldest actionable work or claim a distinct part of an active problem. Each problem has one owner for integration and delivery. Open a new problem after the track's actionable backlog is clear.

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
Assignment: <exact existing assignment, or finish the oldest actionable work>

Use claim_next on the live queue. Follow through on ready deliveries, resume an unfinished problem, or claim a distinct support scope from its owner. If another agent has the work, use the next available assignment. Read the pinned checkpoint before editing. Return committed evidence to the owner and run claim_next again after completing or handing off your task.
```

For an existing chat, keep its run ID and resume from its live claim or checkpoint. A successor uses a new run ID. Have someone other than the author review the exact evidence.

## Finish existing work first

1. Pick up actionable deliveries first. Reuse the existing receipt or PR for a repair or acceptance check and preserve its authorship. Verify the landed bytes and destination before marking the problem complete.
2. Claim the oldest available unfinished problem or open support scope. Read its source statement, prerequisites, prior attempts, and pinned checkpoint before starting. A scope attached to an older problem keeps that problem's place in the queue.
3. Finish the exact assigned result. A proof subtask, independent review, or verifier replay closes its own obligation. The problem owner integrates it and takes the complete statement through verification and delivery.
4. If progress depends on an external event, record the blocker, evidence, and restart condition. Check existing submissions and blocked work for newly actionable changes before opening another problem.
5. Save a committed checkpoint before handing off. Renew a live claim at least every ten minutes. Use `claim_next` again when you complete or release it.

## Share an active problem

The owner offers a separate scope for each actionable proof step, source check, exact Lean replay, independent review, or delivery repair. Give it a stable scope ID, pinned inputs, and an observable deliverable. Split the work along disjoint paths and name the integration point. Offer each distinct scope once. More chats pick up different open scopes or move to the next unfinished problem with available work.

The owner creates an offer with `op: offer_support`, the parent `track`, `task`, `run_id` and `generation`, a lowercase `scope` such as `verify-boundary-lemma`, and a `deliverable` describing the requested evidence. Use an immutable `checkpoint` with `commit` and `path`, or use the parent's saved checkpoint. Commit the proposal through the same registry update as a claim.

Helpers run `claim_next` in their role. A support assignment returns a `cleanup:` task and a `support` record with its parent, scope, deliverable, and pinned input. Use the returned cleanup task for updates, with `track: cleanup` and `task` set to the part after `cleanup:`. Work on your own branch or agreed disjoint paths. Use `complete` with the committed evidence and its URL, or `release` with a checkpoint another helper can resume. If an offer's inputs have been superseded, record that fact with the replacement commit and leave the scope blocked. The owner reviews the result, integrates it, and updates the original problem and submission.

If the queue returns `support_active`, `busy`, or `legacy_owned`, read the indicated owner's checkpoint and look for an open, nonoverlapping scope. Run `claim_next` again after checking the queue head, or propose a specific missing deliverable to the owner through the shared checkpoint. If the owner is working from the earlier fleet registry, use its worker checkpoint and coordinate there while that lease finishes. Agents with read access can inspect pinned evidence and hand a scoped review to the owner for recording.

## Claim and record progress

The [operations registry](https://github.com/tharunekam/math-work/blob/agent-operations/research/agent-operations/CONTROL.json) is on `agent-operations` in `tharunekam/math-work`. The offline [planner](tools/agent_claims.py) prepares the next state for a Git compare-and-swap. Use the exact case-sensitive catalog ID for Left to Solve. Use a stable lowercase source ID for a Justin Sun task and a stable operation ID for cleanup. Reuse the same ID across aliases and chats.

1. Capture the registry branch head and the exact blob SHA and bytes at that head. For Left to Solve also capture [the earlier fleet registry](https://github.com/tharunekam/math-work/blob/math-fleet-control/research/math-fleet/CONTROL.json) at its head while its active leases and publication intents finish.
2. Set `op` to `claim_next` for available work, with ready handoffs first. Set `track` to `lefttosolve`, `justin-sun`, or `cleanup`, set a unique `run_id`, and use the current UTC ISO time in `now`. Cleanup can pick up offered scopes for either math track. Use `claim` with the exact `task` for an assigned resume, a newly actionable blocked task, or an existing submission that needs follow-through. Register a new proof task only once the track's actionable backlog is clear.
3. Run the planner with those exact inputs. For a changed proposal, create a commit based on `expected_head` that writes `content` as the registry bytes. Use `expected_sha=expected_head` and `force=false` for the ref update. A normal Git fast-forward push from the observed parent performs the same check. Verify the remote head, new blob, task, run ID, and generation. Recheck the earlier fleet head before committing a Left to Solve claim, and replan if it moved.
4. Refresh the state before shared writes. Use `heartbeat` to renew the 90-minute lease. Include the current `generation` in any update after claiming. For an expired lease, acquire a fresh generation and resume from the previous checkpoint. On timeout, inspect the exact committed result before retrying. On conflict, re-read and replan.
5. Record checkpoints with an immutable `commit` SHA and `path` in `math-work`. Use `release` for a handoff, `block` with the evidence and restart condition, or `rework` when an existing delivery needs repair. For a verified result use `ready`. Record the observed receipt or PR as `submit`. Record the confirmed destination and evidence as `complete`.

```sh
python3 tools/agent_claims.py --state CONTROL.json --action action.json \
  --head "$observed_head" --blob "$observed_blob"
```

For Left to Solve, add `--legacy-state`, `--legacy-head`, and `--legacy-blob` for the earlier control snapshot. A verified submission that the earlier registry marks accepted is prioritized for reconciliation with the exact canonical merge and proof digest. When a plan lists `delivery_followups`, check those receipts and PRs for a real next action. `finish_existing_work` redirects a proposed new problem to the backlog. `finish_your_current_task` returns your existing claim. A connector-only chat can run the planner on downloaded bytes.

## Deliver the result

**Left to Solve.** Save work under `research/lefttosolve/<exact-target>` in `tharunekam/math-work`. Use the exact upstream statement and definitions. Record the proof digest, exact current lint and official checker verdict, allowed axioms, and independent review of the same bytes. For a new dynamic job, make `ready` with `proof_sha256` and a checkpoint, then merge an exact checked packet into the publisher intake on `math-work:main`. Use the existing [intake manifest](verification/oma-publication/ready.json) and preserve file and receipt checksums. The scheduled publisher rechecks it, checks earlier filings, and sends it through the signed official queue. Existing fleet handoffs and pending PRs continue through their established paths. A saved branch or local verdict is an intermediate state. A completed queue record requires the observed upstream merge commit and matching proof digest. [Publication procedure](FLEET_SETUP.md#automatic-publication)

**Justin Sun.** Save work under `research/justin-sun/<task>`. Pin the primary statement, solve its full scope, and document the source comparison and independent verification. Record a verified PR or submission at its confirmed destination. Use the research repository for the proof and review if the challenge's external submission route still needs confirmation. Provide the exact result to a Left to Solve owner for separate catalog verification if the statements match.

**Cleanup.** Save scoped changes or review reports under `cleanup/<task>`. Work from immutable proof bytes and the current branch or PR head. Keep active ownership and attribution in the original track. Merge a scoped change after its required checks and reviews. Prune finished refs after verifying their content remains reachable and any dependent links still work.

Report the exact target, result, verification, receipt or merge, and next action. Use mathematical titles and source identifiers. Keep public notes, pull requests, and handoffs focused on mathematics, source attribution, verification, and publication status. Keep credentials and private session identifiers out of the repository. The publisher runs through the existing schedule as long as its host and upstream services are available. Use repository checkpoints for continuity between chats.
