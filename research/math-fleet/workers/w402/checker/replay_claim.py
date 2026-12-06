"""Independently reproduce an immutable W402 control checkpoint using the repository planner."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from urllib.parse import quote
from urllib.request import Request, urlopen

REPO = "https://api.github.com/repos/tharunekam/math-work/"
MODERN = "research/agent-operations/CONTROL.json"
LEGACY = "research/math-fleet/CONTROL.json"


def api(path):
    request = Request(REPO + path, headers={"User-Agent":"w402-immutable-checkpoint-replay",
        "Authorization":"Bearer " + os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json"})
    with urlopen(request, timeout=45) as reply:
        return json.load(reply)


def file_at(path, rev, expected=None):
    response = api("contents/" + quote(path, safe="/") + "?ref=" + rev)
    if not response.get("content"):
        response = api("git/blobs/" + response["sha"])
    data = base64.b64decode(response["content"])
    sha = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    if sha != response["sha"] or (expected and expected != sha):
        raise ValueError("immutable Git blob mismatch: " + path)
    return sha, data


def main(plan, output):
    meta = json.loads(plan.read_bytes())
    output.mkdir(parents=True, exist_ok=True)
    old_blob, old_raw = file_at(MODERN, meta["base"], meta["old_blob"])
    new_blob, new_raw = file_at(MODERN, meta["control"], meta["new_blob"])
    legacy_blob, legacy_raw = file_at(LEGACY, meta["legacy_head"])
    _, planner_raw = file_at("tools/agent_claims.py", meta["checkpoint"], meta["source_planner"])
    field = "research/math-fleet/workers/w402/STATE.json"
    _, worker_raw = file_at(field, meta["checkpoint"])
    worker = json.loads(worker_raw)
    assert worker["worker"] == "w402" and worker["run_id"] == "w402-erdos64-two-degree-two"
    target = worker["problem_id"]
    action = dict(track="lefttosolve", task=target, run_id=worker["run_id"], generation=1,
                  op="heartbeat", now=meta["action_time"], checkpoint=dict(commit=meta["checkpoint"], path=field))
    for filename, raw in (("state.json",old_raw),("legacy.json",legacy_raw),("agent_claims.py",planner_raw)):
        (output / filename).write_bytes(raw)
    (output / "action.json").write_bytes(json.dumps(action).encode())
    command = [sys.executable, "agent_claims.py", "--state", "state.json", "--head", meta["base"],
               "--blob", old_blob, "--legacy-state", "legacy.json", "--legacy-head", meta["legacy_head"],
               "--legacy-blob", legacy_blob, "--action", "action.json"]
    result = subprocess.run(command, cwd=output, capture_output=True, timeout=60)
    (output / "planner.stderr").write_bytes(result.stderr)
    (output / "planner.stdout").write_bytes(result.stdout)
    if result.returncode:
        raise RuntimeError(result.stderr.decode(errors="replace"))
    proposed = json.loads(result.stdout)
    assert proposed["changed"] and proposed["status"] == "heartbeat" and proposed["generation"] == 1
    assert proposed["new_blob"] == new_blob and proposed["content"].encode() == new_raw
    assert proposed["expires_at"] == meta["expires"] and proposed["checkpoint"] == action["checkpoint"]
    receipt = dict(command=command, exit=result.returncode, source_planner=meta["source_planner"],
                   bytes_compared=len(new_raw), new_blob=new_blob, control=meta["control"])
    (output / "planner-receipt.json").write_text(json.dumps(receipt,indent=2) + "\n",encoding="utf-8")
    print("W402_ORIGINAL_PLANNER " + json.dumps(receipt,sort_keys=True),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("plan",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    main(args.plan.resolve(),args.output.resolve())
