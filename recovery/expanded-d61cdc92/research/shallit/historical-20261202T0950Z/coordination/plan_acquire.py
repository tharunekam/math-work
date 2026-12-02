"""Plan worker acquisition, optionally with the audited Shallit target, from a fresh fork head."""
from datetime import datetime, timezone
import hashlib
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

directory = Path(__file__).resolve().parent
repo = directory / "snapshot.git"
branch = "research/math-fleet-control"
ref = "refs/snapshot/control"
registry = "research/math-fleet/CONTROL.json"
planner = directory / "coordination.py"
worker = "w10"
run_id = "interactive-w10-20261202-shallit9"
target = "shallit-2014-problem-9"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--with-target", action="store_true")
options = parser.parse_args()
planner_hash = "d21d46667e89f98fc6fae5f2087e22f2c9a054f23297db30f096148efe0a1af0"
assert hashlib.sha256(planner.read_bytes()).hexdigest() == planner_hash

def git(*args, data=None, env=None):
    return subprocess.check_output(["git", "--git-dir", str(repo), *args], input=data, env=env)

def save(name, value):
    (directory / name).write_text(json.dumps(value, indent=2) + "\n")

git("fetch", "--quiet", "--depth=1", "--filter=blob:none", "origin", f"+refs/heads/{branch}:{ref}")
head, base_tree, old_blob = git("rev-parse", ref, f"{ref}^{{tree}}", f"{ref}:{registry}").decode().splitlines()
assert git("ls-tree", head, registry).decode().split()[:3] == ["100644", "blob", old_blob]
raw = git("show", f"{head}:{registry}")
assert git("hash-object", "--stdin", data=raw).decode().strip() == old_blob
(directory / "CONTROL.base.json").write_bytes(raw)
state = json.loads(raw)
assert state["deployment"]["ready"]
lease = state["workers"][worker]["lease"]
if lease is not None:
    raise SystemExit(f"w10 has an existing lease; pause and reconcile: {lease}")

action = {"op": "acquire", "worker": worker, "run_id": run_id,
          "now": datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")}
if options.with_target:
    assert target not in state["targets"]
    assert not any(alias in json.dumps(state).lower() for alias in ("shallit", "hankel"))
    shard = f"w{1 + int(hashlib.sha256(target.encode()).hexdigest(), 16) % 10:02}"
    assert state["assignments"].get(target, shard) == worker
    action["target"] = target
save("action.json", action)
flags = ["--state", str(directory / "CONTROL.base.json"), "--blob-sha", old_blob, "--head-sha", head]
subprocess.run([sys.executable, planner, "plan", *flags, "--action", directory / "action.json",
                "--output", directory / "proposal.json"], check=True)
subprocess.run([sys.executable, planner, "verify-proposal", *flags, "--proposal", directory / "proposal.json",
                "--output", directory / "verification.json"], check=True)
plan = json.loads((directory / "proposal.json").read_text())
next_state = plan["proposed_state"]
assert plan["result"]["changed"] and plan["result"]["outcome"] == "planned"
assert next_state["workers"][worker]["lease"]["target"] == action.get("target")
if options.with_target:
    assert {k: v for k, v in next_state["targets"].items() if k != target} == state["targets"]
    assert next_state["targets"][target]["lease"]["worker"] == worker
    assert next_state["targets"][target]["lease"]["target_generation"] == 1
else:
    assert next_state["targets"] == state["targets"]
assert next_state["assignments"] == state["assignments"]
assert all(state["workers"][w] == next_state["workers"][w] for w in state["workers"] if w != worker)
proposed = plan["proposed_content"].encode("utf-8")
(directory / "CONTROL.proposed.json").write_bytes(proposed)
new_blob = git("hash-object", "-w", "--stdin", data=proposed).decode().strip()
assert new_blob == plan["confirmation"]["control_blob_sha"]
env = {**os.environ, "GIT_INDEX_FILE": str(directory / "local.index")}
git("read-tree", head, env=env)
git("update-index", "--cacheinfo", "100644," + new_blob + "," + registry, env=env)
new_tree = git("write-tree", "--missing-ok", env=env).decode().strip()
assert git("diff-tree", "--name-only", "-r", base_tree, new_tree).decode().splitlines() == [registry]
meta = {"repo": "tharunekam/open-math-agents", "branch": branch, "path": registry, "head": head,
        "base_tree": base_tree, "old_blob": old_blob, "base_revision": state["revision"],
        "new_tree": new_tree, "new_blob": new_blob, "new_revision": next_state["revision"],
        "lease": next_state["workers"][worker]["lease"], "proposed_at": action["now"]}
save("plan-meta.json", meta)
print(json.dumps(meta))
