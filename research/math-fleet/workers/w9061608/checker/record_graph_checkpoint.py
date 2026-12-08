"""Record this worker's mathematical checkpoint with the repository's official claim planner."""
import datetime as dt
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import urllib.request

root = Path.cwd()
worker = "research/math-fleet/workers/w9061608"
modern = "refs/heads/agent-operations"
earlier = "refs/heads/math-fleet-control"
path = "research/agent-operations/CONTROL.json"
legacy_path = "research/math-fleet/CONTROL.json"
key = "Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1"
run = "w9061608-erdos64-publish-20261208"
checkpoint = os.environ["GITHUB_SHA"]
evidence = worker + "/verification/common-graph-reduction.json"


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
if record["conclusion"] != "success" or record["kernel_run"] != 47992338546:
    raise ValueError("missing verified semantic checkpoint")
os.environ["GIT_INDEX_FILE"] = str(root / ".git" / "graph-checkpoint-index")
job_url = "https://api.github.com/repos/tharunekam/math-work/actions/jobs/147227319199"
request = urllib.request.Request(job_url, headers={
    "Accept": "application/vnd.github+json",
    "Authorization": "Bearer " + os.environ["CHECK_JOB_TOKEN"],
})
with urllib.request.urlopen(request, timeout=30) as response:
    job = json.load(response)
step = next(item for item in job["steps"] if item["name"] == record["step"])
if job["run_id"] != record["kernel_run"] or job["head_sha"] != record["source_commit"] or step["conclusion"] != "success":
    raise ValueError("GitHub did not confirm the completed kernel audit")
git("config", "--local", "core.sparseCheckout", "false")
git("config", "user.name", "github-actions[bot]")
git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
for attempt in range(5):
    git("fetch", "--no-tags", "--depth=1", "--filter=blob:none", "origin",
        "+" + modern + ":refs/checkpoint/modern", "+" + earlier + ":refs/checkpoint/legacy")
    parent = text("rev-parse", "refs/checkpoint/modern")
    legacy_head = text("rev-parse", "refs/checkpoint/legacy")
    state = git("show", parent + ":" + path)
    existing = json.loads(state)["tasks"]["lefttosolve:" + key]
    if existing["run_id"] != run or existing["generation"] != 2 or existing["phase"] != "work":
        raise ValueError("this worker no longer owns the graph proof")
    if existing.get("checkpoint") == {"commit": checkpoint, "path": evidence}:
        print("Checkpoint already recorded", parent)
        break
    action = dict(op="heartbeat", track="lefttosolve", task=key, run_id=run, generation=2,
                  now=dt.datetime.now(dt.UTC).isoformat().replace("+00:00", "Z"),
                  checkpoint={"commit": checkpoint, "path": evidence})
    plan = claims.plan(state, action, parent, text("rev-parse", parent + ":" + path),
                       legacy_raw=git("show", legacy_head + ":" + legacy_path),
                       legacy_head=legacy_head, legacy_blob=text("rev-parse", legacy_head + ":" + legacy_path))
    if plan["status"] != "heartbeat" or not plan["changed"]:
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
                  "Erdős 64: checkpoint seven verified graph declarations for W9061608")
    if head(earlier) != legacy_head or head(modern) != parent:
        continue
    pushed = subprocess.run(["git", "push", "origin", commit + ":" + modern])
    if pushed.returncode:
        if head(modern) != parent:
            continue
        pushed.check_returncode()
    git("fetch", "--no-tags", "--depth=2", "origin", "+" + modern + ":refs/checkpoint/confirmed")
    confirmed = json.loads(git("show", "refs/checkpoint/confirmed:" + path))["tasks"]["lefttosolve:" + key]
    if confirmed["checkpoint"] != action["checkpoint"] or confirmed["run_id"] != run or confirmed["generation"] != 2:
        raise ValueError("received a different checkpoint after push")
    print("recorded", commit, blob, confirmed["expires_at"])
    break
else:
    raise RuntimeError("concurrent control updates exhausted retries")
