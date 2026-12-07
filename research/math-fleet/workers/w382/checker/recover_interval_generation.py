"""Reacquire the original finite interval task and attach its immutable kernel checkpoint."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

TASK = "Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1"
RUN = "w382-erdos142-interval90"
WORKER = "research/math-fleet/w382"
CHECKPOINT = "343efacb1d1fb95e3a7c0bf602a0f8c8ae13769c"
SOURCE = "tools/agent_claims.py"
SOURCE_BLOB = "542477b7681c3b2c082689038e4fd6d59bc5a66b"
MODERN = "agent-operations"
LEGACY = "math-fleet-control"
REGISTRY = "research/agent-operations/CONTROL.json"
OLD_REGISTRY = "research/math-fleet/CONTROL.json"
STATE = "research/math-fleet/workers/w382/STATE.json"
STATE_BLOB = "0318399f146b4054a0a95cc24dc4ccc7c1b78f6d"
OUT = Path(os.environ["RUNNER_TEMP"]) / "w382-guard-receipt.json"
history = []

def git(*args, data=None, env=None):
    proc = subprocess.run(["git", *args], input=data, capture_output=True, env=env)
    if proc.returncode:
        raise RuntimeError(proc.stderr.decode(errors="replace"))
    return proc.stdout

def oid(*args, **kwargs):
    return git(*args, **kwargs).decode().strip()

def now():
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")

def fetch():
    names = [MODERN, LEGACY, "main"]
    git("fetch", "--no-tags", "--depth=1", "origin",
        *[f"+refs/heads/{n}:refs/remotes/origin/{n}" for n in names])
    return {n: oid("rev-parse", f"refs/remotes/origin/{n}") for n in names}

def snapshot(commit, path):
    spec = commit + ":" + path
    return git("show", spec), oid("rev-parse", spec)

def live_heads():
    rows = oid("ls-remote", "origin", "refs/heads/" + MODERN, "refs/heads/" + LEGACY)
    return {row.split()[1].removeprefix("refs/heads/"): row.split()[0] for row in rows.splitlines()}

def apply_plan(planner, heads, action, previous):
    raw, blob = snapshot(heads[MODERN], REGISTRY)
    legacy, old_blob = snapshot(heads[LEGACY], OLD_REGISTRY)
    result = planner(raw, action, heads[MODERN], blob, legacy_raw=legacy,
                     legacy_head=heads[LEGACY], legacy_blob=old_blob)
    item = {"action": action, "prior": previous, "legacy_blob": old_blob,
            "planner_commit": heads["main"], "planner_blob": SOURCE_BLOB,
            "result": {k:v for k,v in result.items() if k != "content"}}
    history.append(item)
    if not result["changed"]:
        return None
    if result["status"] != action["op"] or result["run_id"] != RUN:
        raise RuntimeError("planner action mismatch")
    expected_generation = 3
    if result["generation"] != expected_generation:
        raise RuntimeError("changed generation")
    content = result["content"].encode()
    item["sha256"] = hashlib.sha256(content).hexdigest()
    new_blob = oid("hash-object", "-w", "--stdin", data=content)
    if result["new_blob"] != new_blob:
        raise RuntimeError("planner and Git disagree on new blob")
    env = dict(os.environ, GIT_INDEX_FILE=str(OUT.with_suffix(".index")))
    git("read-tree", heads[MODERN], env=env)
    git("update-index", "--cacheinfo", f"100644,{new_blob},{REGISTRY}", env=env)
    tree = oid("write-tree", env=env)
    msg = "W382 " + action["op"] + " for the 90-site Erdos142 task"
    commit = oid("commit-tree", tree, "-p", heads[MODERN], "-m", msg)
    diff = oid("diff", "--name-only", heads[MODERN], commit).splitlines()
    if diff != [REGISTRY]:
        raise RuntimeError("unexpected registry diff")
    expect = {n: heads[n] for n in (MODERN, LEGACY)}
    if live_heads() != expect:
        raise RuntimeError("registry changed before write; fresh planning required")
    item["proposed_commit"] = commit
    try:
        git("push", "--porcelain", "origin", f"{commit}:refs/heads/{MODERN}")
    except RuntimeError:
        if live_heads().get(MODERN) != commit:
            raise
    after = live_heads()
    item["heads_after"] = after
    if after != {MODERN:commit, LEGACY:heads[LEGACY]}:
        raise RuntimeError("registry head changed during readback; inspect receipt")
    item["commit"] = commit
    return commit

def execute():
    if os.environ.get("GITHUB_REPOSITORY") != "tharunekam/math-work" or os.environ.get("GITHUB_REF_NAME") != WORKER:
        raise RuntimeError("wrong repository or branch")
    if oid("rev-parse", CHECKPOINT + ":" + STATE) != STATE_BLOB:
        raise RuntimeError("immutable worker checkpoint differs")
    heads = fetch()
    code, blob = snapshot(heads["main"], SOURCE)
    if blob != SOURCE_BLOB:
        raise RuntimeError("canonical planner changed; inspect new version")
    scope = {"__name__": "w382_verified_agent_claims"}
    exec(compile(code, SOURCE, "exec"), scope)
    planner = scope["plan"]
    current = json.loads(snapshot(heads[MODERN], REGISTRY)[0])["tasks"]["lefttosolve:" + TASK]
    if current["run_id"] != RUN or current["phase"] != "work":
        history.append({"status":"ownership changed", "observed":current})
        return
    if current["generation"] != 2:
        history.append({"status":"superseded attempt", "observed":current})
        return
    action = dict(op="claim", task=TASK, track="lefttosolve", run_id=RUN, now=now())
    commit = apply_plan(planner, heads, action, current)
    if commit is None:
        return
    heads = fetch()
    if heads[MODERN] != commit:
        raise RuntimeError("claim accepted; heartbeat requires a new snapshot")
    current = json.loads(snapshot(commit, REGISTRY)[0])["tasks"]["lefttosolve:" + TASK]
    action.update(op="heartbeat", now=now(), generation=3, checkpoint={"commit":CHECKPOINT,"path":STATE})
    apply_plan(planner, heads, action, current)

try:
    execute()
finally:
    OUT.write_text(json.dumps({"python":sys.version, "job_commit":os.environ.get("GITHUB_SHA"),
                               "operations":history}, indent=2, sort_keys=True)+"\n")
    print(OUT.read_text())
