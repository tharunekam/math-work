"""Prepare an official planner output for a connector compare-and-swap."""
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
TASK = "publisher-green14-dependency-retry-20261204"
RUN = "math04-review-20261204"
BRANCH = "cleanup/publisher-green14-dependency-retry-20261204"

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])

if os.environ.get("GITHUB_REF") != "refs/heads/" + BRANCH:
    raise SystemExit("This read-only plan is scoped to the repair branch.")
head = os.environ["GITHUB_SHA"]
if git("rev-parse", "HEAD").decode().strip() != head:
    raise SystemExit("The checked-out head differs from the workflow head.")
subprocess.run(["git", "-C", str(ROOT), "fetch", "--depth=1", "--no-tags", "origin",
                "refs/heads/agent-operations"], check=True)
registry_head = git("rev-parse", "FETCH_HEAD").decode().strip()
path = "research/agent-operations/CONTROL.json"
raw = git("show", registry_head + ":" + path)
blob = git("rev-parse", registry_head + ":" + path).decode().strip()
spec = importlib.util.spec_from_file_location("agent_claims", ROOT / "tools/agent_claims.py")
planner = importlib.util.module_from_spec(spec)
spec.loader.exec_module(planner)
record = json.loads(raw)["tasks"].get("cleanup:" + TASK, {})
if record.get("run_id") != RUN or record.get("generation") != 1 or not planner.live(
        record.get("expires_at"), dt.datetime.now(dt.UTC)):
    print("OPS_PLAN_SKIPPED: the claimed generation is no longer live")
else:
    proposal = planner.plan(raw, {
        "op": "heartbeat", "track": "cleanup", "task": TASK, "run_id": RUN,
        "generation": 1, "now": dt.datetime.now(dt.UTC).isoformat(),
        "checkpoint": {"commit": head, "path": "cleanup/" + TASK + "/README.md"}
    }, registry_head, blob)
    content = proposal.pop("content")
    proposal["new_record"] = json.loads(content)["tasks"]["cleanup:" + TASK]
    # The publisher of this delta must reconstruct the whole registry and verify
    # its Git blob is exactly new_blob, then use expected_head without force.
    print("OPS_PLAN_JSON:" + json.dumps(proposal, ensure_ascii=False, sort_keys=True))
