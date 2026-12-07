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
WORKER = "research/math-fleet/workers/w402/"
TASK = "Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1"
RUN = "w402-erdos64-two-degree-two"
MODERN = ("agent-operations", "research/agent-operations/CONTROL.json")
LEGACY = ("math-fleet-control", "research/math-fleet/CONTROL.json")

def api(path, payload=None, method=None):
    headers = {"User-Agent": "w402-checkpoint", "Accept": "application/vnd.github+json",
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
    assert os.environ["GITHUB_REPOSITORY"] == REPO and os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w402"
    cfg = json.loads(Path(__file__).with_name("checkpoint-plan.json").read_text())
    loc = {"commit": cfg["commit"], "path": WORKER + "unseeded-pair/memo/core-accepted/BundleInvariant.json"}
    orig = api("contents/" + loc["path"] + "?ref=" + loc["commit"])
    archived = json.loads(base64.b64decode(orig["content"]))
    assert blob(base64.b64decode(orig["content"])) == orig["sha"] == cfg["checkpoint_blob"]
    assert archived["passed"] is True and archived["exit"] == 0
    assert archived["source"] == "d844530af4a8cf50219079027309f822e582632726912b702e996e4b4e583edf"
    assert archived["object"] == "e302a32bfe3a96178d933ee23f5663b33143131f35d684041422f31602b0d2a0"
    assert archived["object_bytes"] == 268544
    assert set(archived["reports"]) == {
        "W402.GrowthProgram.addEdge_symmetric", "W402.GrowthProgram.addFresh_size",
        "W402.GrowthProgram.bundles_members", "W402.GrowthProgram.bundles_preserve"}
    for axioms in archived["reports"].values():
        assert set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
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
        checkpoint = loc
        prior = record.get("checkpoint") or {}
        if prior.get("commit") and prior["commit"] != loc["commit"]:
            if not prior.get("path", "").startswith(WORKER):
                print("A checkpoint outside this worker now owns the handoff.")
                return
            relation = api("compare/" + loc["commit"] + "..." + prior["commit"] + "?per_page=1")
            if relation["status"] == "ahead":
                checkpoint = prior
            elif relation["status"] != "behind":
                print("The candidate and recorded checkpoints do not share the required ancestry.")
                return
        expires = datetime.fromisoformat(record["expires_at"])
        if expires <= now:
            print("The lease expired before this checkpoint could be applied.")
            return
        if expires > now + timedelta(minutes=65):
            print("The verified worker already holds a fresh lease.", record["expires_at"])
            return
        action = dict(track="lefttosolve", task=TASK, run_id=RUN, generation=record["generation"],
                      op="heartbeat", now=now.isoformat(), checkpoint=checkpoint)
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
        assert result["checkpoint"] == checkpoint and result["generation"] == record["generation"]
        assert blob(result["content"].encode()) == result["new_blob"]
        if head(LEGACY[0]) != legacy or head(MODERN[0]) != state:
            time.sleep(1)
            continue
        oldtree = api("git/commits/" + state)["tree"]["sha"]
        item = dict(path=MODERN[1], mode="100644", type="blob", content=result["content"])
        tree = api("git/trees", {"base_tree": oldtree, "tree": [item]})["sha"]
        new = api("git/commits", {"message": "W402 retain protected ownership with the accepted compact graph invariant",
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
        assert live["checkpoint"] == checkpoint and live["expires_at"] == result["expires_at"]
        print(json.dumps(dict(commit=new, blob=written["sha"], generation=live["generation"],
                              checkpoint=checkpoint, expires_at=live["expires_at"]), indent=2))
        return
    raise RuntimeError("The two live snapshots changed during all guarded attempts.")

if __name__ == "__main__":
    main()
