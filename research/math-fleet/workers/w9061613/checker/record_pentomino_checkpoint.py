"""Record this worker's mathematical checkpoint with the repository's official claim planner."""
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import subprocess

root = Path.cwd()
worker = "research/math-fleet/workers/w9061613"
modern = "refs/heads/agent-operations"
earlier = "refs/heads/math-fleet-control"
path = "research/agent-operations/CONTROL.json"
legacy_path = "research/math-fleet/CONTROL.json"
key = "oeis-a214294"
run = "w9061613-a214294-registered-h2-20261208"
checkpoint = os.environ["GITHUB_SHA"]
evidence = worker + "/STATE.json"


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data)


def head(ref):
    return git("ls-remote", "--refs", "origin", ref).decode().split()[0]


def text(*args):
    return git(*args).decode().strip()


spec = importlib.util.spec_from_file_location("claims", root / "tools/agent_claims.py")
claims = importlib.util.module_from_spec(spec)
spec.loader.exec_module(claims)
assert text("rev-parse", "HEAD") == checkpoint
record = json.loads((root / evidence).read_bytes())
if record["problem_id"] != "oeis-a214294.R2.H2" or record["status"] != "IN_PROGRESS":
    raise ValueError("incorrect worker checkpoint scope")
cutoff = json.loads((root / worker / "checker/zones-cutoff.json").read_bytes())
if cutoff["original_source_sha256"] != "3d7989b2d5f7bffa27da4e2b5b02400f716062164ced3da18633db914c995689" or cutoff["exit_status"] != 0:
    raise ValueError("incorrect cutoff receipt")
if text("hash-object", str(root / worker / "resolution/Resolution.lean")) != "a80892e329dab202ffa95ff5ccd7c17def33ae55":
    raise ValueError("incorrect resolution kernel")
if text("hash-object", str(root / "tools/agent_claims.py")) != "542477b7681c3b2c082689038e4fd6d59bc5a66b":
    raise ValueError("unexpected official planner version")
os.environ["GIT_INDEX_FILE"] = str(root / ".git" / "pentomino-checkpoint-index")
git("config", "--local", "core.sparseCheckout", "false")
git("config", "user.name", "github-actions[bot]")
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
for attempt in range(12):
    git("fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin",
        "+" + modern + ":refs/checkpoint/modern", "+" + earlier + ":refs/checkpoint/legacy")
    parent = text("rev-parse", "refs/checkpoint/modern")
    legacy_head = text("rev-parse", "refs/checkpoint/legacy")
    state = git("show", parent + ":" + path)
    existing = json.loads(state)["tasks"]["lefttosolve:" + key]
    if existing["run_id"] != run or existing["generation"] < 15 or existing["phase"] != "work":
        raise ValueError("this worker no longer owns the pentomino proof")
    now = dt.datetime.now(dt.UTC)
    live = claims.live(existing["expires_at"], now)
    if live and existing.get("checkpoint") == {"commit": checkpoint, "path": evidence}:
        print("Checkpoint already recorded", parent)
        break
    operation = "heartbeat" if live else "claim"
    action = dict(op=operation, track="lefttosolve", task=key, run_id=run,
                  generation=existing["generation"], now=claims.timestamp(now),
                  checkpoint={"commit": checkpoint, "path": evidence})
    plan = claims.plan(state, action, parent, text("rev-parse", parent + ":" + path),
                       legacy_raw=git("show", legacy_head + ":" + legacy_path),
                       legacy_head=legacy_head, legacy_blob=text("rev-parse", legacy_head + ":" + legacy_path))
    if plan["status"] != operation or not plan["changed"]:
        raise ValueError("registry rejected worker checkpoint: " + plan["status"])
    blob = git("hash-object", "-w", "--stdin", data=plan["content"].encode()).decode().strip()
    assert blob == plan["new_blob"]
    # The index is used only for this job. Start with the complete current control tree.
    git("read-tree", parent)
    git("update-index", "--cacheinfo", "100644," + blob + "," + path)
    tree = text("write-tree")
    if text("diff-tree", "--no-commit-id", "-r", "--name-only", parent, tree) != path:
        raise ValueError("checkpoint would change an unrelated file")
    commit = text("commit-tree", tree, "-p", parent, "-m",
                  "A214294: checkpoint the corner resolution and geometric receipts for W9061613")
    if head(earlier) != legacy_head or head(modern) != parent:
        continue
    pushed = subprocess.run(["git", "push", "origin", commit + ":" + modern])
    if pushed.returncode:
        if head(modern) != parent:
            continue
        pushed.check_returncode()
    git("fetch", "--no-tags", "--depth=2", "origin", "+" + modern + ":refs/checkpoint/confirmed")
    confirmed = json.loads(git("show", "refs/checkpoint/confirmed:" + path))["tasks"]["lefttosolve:" + key]
    if confirmed["run_id"] != run or confirmed["generation"] != plan["generation"]:
        raise ValueError("received a different owner after push")
    if operation == "claim":
        print("renewed expired ownership", commit, confirmed["generation"])
        continue
    if confirmed["checkpoint"] != action["checkpoint"]:
        raise ValueError("received a different checkpoint after push")
    print("recorded", commit, blob, confirmed["expires_at"])
    break
else:
    raise RuntimeError("concurrent control updates exhausted retries")
