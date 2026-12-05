"""Ask the published planner for independent proposals from the same fresh snapshots."""
from datetime import datetime, timezone
from hashlib import sha1, sha256
from pathlib import Path
import json
import subprocess

def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()

def blob(body):
    return sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()

ops = Path("operations")
legacy = Path("legacy")
config = json.loads(Path("evidence/research/math-fleet/lease-recovery/request.json").read_bytes())
out = Path("result")
out.mkdir(exist_ok=True)
state = "research/agent-operations/CONTROL.json"
prior = "research/math-fleet/CONTROL.json"
planner = "tools/agent_claims.py"
script_sha = git(ops, "rev-parse", "HEAD:"+planner)
assert script_sha == config["planner_blob"] == blob((ops/planner).read_bytes())
bindings = []
for root, path in ((ops, state), (legacy, prior)):
    head = git(root, "rev-parse", "HEAD")
    item = git(root, "rev-parse", "HEAD:"+path)
    raw = (root/path).read_bytes()
    assert blob(raw) == item
    bindings.append((head, item))
modern, older = bindings
now = datetime.now(timezone.utc).isoformat(timespec="seconds").replace("+00:00", "Z")
before = json.loads((ops/state).read_bytes())
summary = {"planner_blob": script_sha, "utc": now, "modern": modern, "legacy": older, "proposals": []}
for row in config["requests"]:
    key = "lefttosolve:" + row["task"]
    assert key in before["tasks"]
    action = {"op": "claim", "track": "lefttosolve", "task": row["task"],
              "run_id": row["run_id"], "now": now}
    path = out/(row["run_id"]+"-action.json")
    path.write_text(json.dumps(action)+"\n")
    args = ["python3", "-I", str(ops/planner), "--state", str(ops/state), "--action", str(path),
            "--head", modern[0], "--blob", modern[1], "--legacy-state", str(legacy/prior),
            "--legacy-head", older[0], "--legacy-blob", older[1]]
    raw = subprocess.check_output(args)
    (out/(row["run_id"]+"-proposal.json")).write_bytes(raw)
    proposal = json.loads(raw)
    assert (proposal["expected_head"], proposal["expected_blob"]) == modern
    assert proposal["legacy_head"] == older[0]
    item = {k: v for k, v in proposal.items() if k not in ("content", "earlier_tasks")}
    if proposal["changed"]:
        body = proposal["content"].encode()
        assert blob(body) == proposal["new_blob"]
        after = json.loads(body)
        assert after["revision"] == before["revision"]+1
        assert {k for k in before["tasks"] if before["tasks"][k] != after["tasks"][k]} == {key}
        assert set(after["tasks"]) == set(before["tasks"])
        item["record"] = after["tasks"][key]
        item["content_sha256"] = sha256(body).hexdigest()
    summary["proposals"].append(item)
(out/"summary.json").write_text(json.dumps(summary, indent=2)+"\n")
print(json.dumps(summary, sort_keys=True))
