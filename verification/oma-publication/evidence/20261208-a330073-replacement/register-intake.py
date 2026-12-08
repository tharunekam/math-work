"""Register one replacement intake using the canonical operations planner."""
import datetime as dt
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import time

RECORD = Path("research/agent-operations/CONTROL.json")
TASK = "reconcile.w9061628.publisher.intake.623"
RUN = "w9061628-4635-a330073-intake-623"
CHECKPOINT = {"commit": "8711c14b6cdbb395ddd678ec97001dea9921cd05", "path": "verification/oma-publication/evidence/20261208-a330073-replacement/intake-623-receipt.json"}
BRANCH = "agent-operations"
ROOT = Path.cwd()
WORK = ROOT / "registry"
PLANFILE = ROOT / "planner" / "tools" / "agent_claims.py"
spec = importlib.util.spec_from_file_location("claims", PLANFILE)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

def git(*args, check=True):
    return subprocess.run(["git", "-C", str(WORK), *args], check=check, text=True, capture_output=True, timeout=100)

def tip():
    git("fetch", "--no-tags", "origin", "+refs/heads/agent-operations:refs/remotes/origin/agent-operations")
    return git("rev-parse", "refs/remotes/origin/agent-operations").stdout.strip()

git("config", "user.name", "github-actions[bot]")
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
for attempt in range(7):
    head = tip()
    git("checkout", "--detach", "-f", head)
    raw = (WORK / RECORD).read_bytes()
    state = json.loads(raw)
    row = state["tasks"].get("cleanup:" + TASK)
    if row and row.get("phase") in {"ready", "submitted", "complete"}:
        if row.get("checkpoint") != CHECKPOINT and row.get("phase") == "ready":
            raise RuntimeError("intake already has a different immutable ready checkpoint")
        print(json.dumps({"operations_head": head, "row": row, "checkpoint": CHECKPOINT}))
        sys.exit(0)
    if row and row.get("run_id") != RUN:
        raise RuntimeError("existing reconciliation scope belongs to another owner")
    now = dt.datetime.now(dt.UTC)
    action = {"op": "claim", "track": "cleanup", "task": TASK, "run_id": RUN, "now": now.replace(microsecond=0).isoformat()}
    if row and row.get("expires_at") and module.live(row["expires_at"], now):
        action.update(op="ready", generation=row["generation"], checkpoint=CHECKPOINT)
    blob = git("rev-parse", f"{head}:{RECORD}").stdout.strip()
    proposal = module.plan(raw, action, head, blob)
    if not proposal["changed"] or proposal["expected_head"] != head or proposal["expected_blob"] != blob:
        raise ValueError(f"canonical planner declined exact scope: {proposal['status']}")
    content = proposal["content"].encode("utf-8")
    if module.git_blob(content) != proposal["new_blob"]:
        raise ValueError("planner output hash mismatch")
    (WORK / RECORD).write_bytes(content)
    git("add", "--", str(RECORD))
    git("commit", "-m", "A330073: " + action["op"] + " the immutable publisher-intake 623 checkpoint")
    try:
        pushed = git("push", "origin", "HEAD:refs/heads/agent-operations", check=False)
    except subprocess.TimeoutExpired:
        pushed = None
    # The next iteration reads the remote after both a successful and an ambiguous write.
    if pushed is not None and pushed.returncode:
        print("Remote advanced or push unavailable; the next read reconciles the exact task.")
    time.sleep(1)
raise RuntimeError("registry kept moving before the exact handoff could be confirmed")
