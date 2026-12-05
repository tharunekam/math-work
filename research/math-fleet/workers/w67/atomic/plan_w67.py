"""Plan only the changes to the W67 ownership records; never write a remote."""
import json
from pathlib import Path
import sys

# Use the operations registry implementation in this exact worker checkout.
sys.path.insert(0, str(Path(__file__).resolve().parents[5] / "tools"))
from agent_claims import CATALOG_ID, LEASE, git_blob, identifier, live, plan, read_snapshot, timestamp, utc


OPS = "agent-operations"
LEGACY = "math-fleet-control"
WORKER = "research/math-fleet/w67"
BASE = "research/math-fleet/workers/w67"
PATHS = {OPS: "research/agent-operations/CONTROL.json",
         LEGACY: "research/math-fleet/CONTROL.json", WORKER: BASE + "/STATE.json"}


def json_file(data):
    return json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def proposal(snaps, action, prior_claim=None):
    op, legacy, work = (snaps[b] for b in (OPS, LEGACY, WORKER))
    task, run, verb = (action[k] for k in ("task", "run_id", "op"))
    identifier(task, CATALOG_ID, "catalogue task")
    if not run.startswith("w67-") or verb not in {"claim", "heartbeat", "release"}:
        raise ValueError("unsupported w67 run or operation")
    now = utc(action["now"])
    state = read_snapshot(op["raw"], op["head"], op["blob"])
    prior = read_snapshot(legacy["raw"], legacy["head"], legacy["blob"])
    worker = read_snapshot(work["raw"], work["head"], work["blob"])
    if worker.get("worker") != "w67":
        raise ValueError("unexpected worker state")
    key = "lefttosolve:" + task
    old = state["tasks"].get(key)
    heads = {b: {k: v for k, v in snap.items() if k != "raw"} for b, snap in snaps.items()}
    out = {"changed": False, "task": key, "run_id": run, "observed": heads}
    if prior_claim and (prior_claim.get("problem_id"), prior_claim.get("run_id")) != (task, run):
        return {**out, "status": "conflicting_worker_run_file"}
    marker = worker.get("new_problem_claim")
    if marker and marker.get("status") != "RELEASED" and (
        marker.get("problem_id"), marker.get("run_id")
    ) != (task, run):
        return {**out, "status": "worker_busy", "owner": marker}
    if verb == "claim":
        if old is not None:
            same = old.get("run_id") == run and live(old.get("expires_at"), now)
            return {**out, "status": "owned" if same else "existing_exact_record", "record": old}
        if task in prior["targets"]:
            return {**out, "status": "existing_legacy_record", "record": prior["targets"][task]}
        for other_key, row in state["tasks"].items():
            if live(row.get("expires_at"), now) and (
                row.get("run_id") == run or row.get("worker") == "w67" or
                WORKER in (row.get("worker_branch"), row.get("branch"))
            ):
                return {**out, "status": "worker_busy", "other_task": other_key}
        if prior_claim is not None:
            return {**out, "status": "existing_worker_run_file", "claim": prior_claim}
    elif not old or old.get("run_id") != run:
        return {**out, "status": "not_owner"}

    normal = plan(op["raw"], action, op["head"], op["blob"], legacy_raw=legacy["raw"],
                  legacy_head=legacy["head"], legacy_blob=legacy["blob"])
    priority = verb == "claim" and old is None and normal["status"] == "finish_existing_work"
    if priority:
        # The explicit screened assignment orders the new target ahead of unrelated
        # jobs. Existing task and legacy lease records are retained.
        state["tasks"][key] = {"phase": "work", "generation": 1, "checkpoint": None,
                               "run_id": run, "opened_at": timestamp(now),
                               "expires_at": timestamp(now + LEASE)}
        state["revision"] += 1
    else:
        if not normal["changed"]:
            return {**out, "status": normal["status"]}
        state = json.loads(normal["content"])
    entry = state["tasks"][key]
    if verb == "claim":
        entry.update(worker="w67", worker_branch=WORKER,
                     problem_url="https://www.lefttosolve.com/p/" + task)
        if priority:
            entry["reason"] = "Explicit target assignment after catalogue, exact-path and ownership screening."
    status = "RELEASED" if verb == "release" else "IN_PROGRESS"
    claim = {**(prior_claim or {}), "problem_id": task, "url": "https://www.lefttosolve.com/p/" + task,
             "timestamp": entry["opened_at"], "updated_at": timestamp(now), "worker": "w67",
             "worker_branch": WORKER, "run_id": run, "generation": entry["generation"],
             "expires_at": entry["expires_at"], "status": status}
    if entry.get("checkpoint"):
        claim["checkpoint"] = entry["checkpoint"]
    claim_path = BASE + "/runs/" + run + "/CLAIM.json"
    worker.update(new_problem_claim=claim, updated_at=timestamp(now))
    changes = {
        OPS: {PATHS[OPS]: json_file(state)},
        WORKER: {PATHS[WORKER]: json_file(worker), claim_path: json_file(claim)},
    }
    return {**out, "changed": True, "status": verb, "generation": entry["generation"],
            "expires_at": entry["expires_at"], "priority_exception": priority,
            "proposed": {b: {p: {"content": raw, "blob": git_blob(raw.encode())}
                             for p, raw in files.items()} for b, files in changes.items()}}

