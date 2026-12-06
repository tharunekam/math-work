"""Apply the repository planner to this one worker's immutable research checkpoint."""
import base64
from datetime import datetime, timedelta, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen

REPO = "tharunekam/math-work"
ROOT = Path(__file__).resolve().parents[5]
WORKER = "research/math-fleet/workers/w382/"
TASK = "Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1"
RUN = "w382-erdos142-interval90"
MODERN = ("agent-operations", "research/agent-operations/CONTROL.json")
LEGACY = ("math-fleet-control", "research/math-fleet/CONTROL.json")

def api(path, payload=None, method=None):
    headers = {"User-Agent": "w382-checkpoint", "Accept": "application/vnd.github+json",
               "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"]}
    data = None if payload is None else json.dumps(payload).encode()
    request = Request("https://api.github.com/repos/" + REPO + "/" + path,
                      data=data, headers=headers, method=method)
    with urlopen(request, timeout=25) as reply:
        return json.load(reply)

def head(branch):
    return api("git/ref/heads/" + branch)["object"]["sha"]

def snapshot(branch, path):
    commit = head(branch)
    info = api("contents/" + path + "?ref=" + commit)
    if not info.get("content") or info.get("encoding") != "base64":
        info = api("git/blobs/" + info["sha"])
    raw = base64.b64decode(info["content"])
    assert blob(raw) == info["sha"]
    return commit, info["sha"], raw

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def main():
    assert os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w382"
    cfg = json.loads(Path(__file__).with_name("checkpoint-plan.json").read_text())
    worker_head = head("research/math-fleet/w382")
    state_path = WORKER + "STATE.json"
    commits = api("commits?sha=" + worker_head + "&path=" + state_path + "&per_page=1")
    assert len(commits) == 1
    loc = {"commit": commits[0]["sha"], "path": state_path}
    orig = api("contents/" + state_path + "?ref=" + loc["commit"])
    raw_state = base64.b64decode(orig["content"])
    assert blob(raw_state) == orig["sha"]
    archived = json.loads(raw_state)
    assert archived["run_id"] == RUN and archived["problem_id"] == TASK
    if archived["status"] != "IN_PROGRESS":
        print("The worker state has already advanced to", archived["status"])
        return
    if cfg["commit"] != loc["commit"]:
        ancestry = api("compare/" + cfg["commit"] + "..." + loc["commit"] + "?per_page=1")
        assert ancestry["status"] == "ahead", "checkpoint is outside the planned worker history"
    planner = ROOT / "tools/agent_claims.py"
    assert blob(planner.read_bytes()) == "542477b7681c3b2c082689038e4fd6d59bc5a66b"
    key = "lefttosolve:" + TASK
    for attempt in range(12):
        state, state_blob, raw = snapshot(*MODERN)
        legacy, legacy_blob, early = snapshot(*LEGACY)
        record = json.loads(raw)["tasks"][key]
        now = datetime.now(timezone.utc)
        if record["run_id"] != RUN or record["generation"] != cfg["generation"] or record["phase"] != "work":
            print("The registered task has changed owner, generation, or phase.")
            return
        expires = datetime.fromisoformat(record["expires_at"])
        if expires <= now:
            print("The lease expired before this checkpoint could be applied.")
            return
        if expires > now + timedelta(minutes=65):
            print("The verified worker already holds a fresh lease.", record["expires_at"])
            return
        last = record.get("checkpoint") or {}
        if last.get("path") == state_path and last.get("commit") != loc["commit"]:
            ancestry = api("compare/" + last["commit"] + "..." + loc["commit"] + "?per_page=1")
            if ancestry["status"] != "ahead":
                print("The guarded registry already points to a later or different worker state.")
                return
        action = dict(track="lefttosolve", task=TASK, run_id=RUN, generation=record["generation"],
                      op="heartbeat", now=now.isoformat(), checkpoint=loc)
        with TemporaryDirectory() as temp:
            src = Path(temp)
            (src/"state").write_bytes(raw)
            (src/"legacy").write_bytes(early)
            (src/"action").write_text(json.dumps(action))
            cmd = [sys.executable, str(planner), "--state", str(src/"state"), "--head", state,
                   "--blob", state_blob, "--legacy-state", str(src/"legacy"), "--legacy-head", legacy,
                   "--legacy-blob", legacy_blob, "--action", str(src/"action")]
            result = json.loads(subprocess.check_output(cmd, text=True))
        if not result["changed"]:
            print("Planner returned", result["status"])
            return
        assert result["status"] == "heartbeat" and result["expected_blob"] == state_blob
        assert result["expected_head"] == state and result["legacy_head"] == legacy
        assert result["checkpoint"] == loc and result["generation"] == record["generation"]
        assert blob(result["content"].encode()) == result["new_blob"]
        if head(LEGACY[0]) != legacy or head(MODERN[0]) != state:
            time.sleep(1)
            continue
        oldtree = api("git/commits/" + state)["tree"]["sha"]
        item = dict(path=MODERN[1], mode="100644", type="blob", content=result["content"])
        tree = api("git/trees", {"base_tree": oldtree, "tree": [item]})["sha"]
        new = api("git/commits", {"message": "W382 checkpoint the certified contiguous families and dense-fringe obstruction search",
                                  "tree": tree, "parents": [state]})["sha"]
        if head(LEGACY[0]) != legacy:
            continue
        try:
            api("git/refs/heads/" + MODERN[0], {"sha": new, "force": False}, "PATCH")
        except HTTPError as error:
            if error.code not in (409, 422):
                raise
            time.sleep(1)
            continue
        written = api("contents/" + MODERN[1] + "?ref=" + new)
        assert written["sha"] == result["new_blob"]
        _, _, current = snapshot(*MODERN)
        live = json.loads(current)["tasks"][key]
        assert live["run_id"] == RUN and live["generation"] == record["generation"]
        assert live["checkpoint"] == loc and live["expires_at"] == result["expires_at"]
        print(json.dumps(dict(commit=new, blob=written["sha"], generation=live["generation"],
                              checkpoint=loc, expires_at=live["expires_at"]), indent=2))
        return
    raise RuntimeError("The two live snapshots changed during all guarded attempts.")

if __name__ == "__main__":
    main()
