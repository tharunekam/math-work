"""Renew the existing W843 generation-5 claim using the current official planner."""
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

REPO = "tharunekam/math-work"
TASK = "Erdos687.erdos_687.parts.iii"
RUN = "w843-erdos687-jacobsthal"
MODERN = "research/agent-operations/CONTROL.json"
LEGACY = "research/math-fleet/CONTROL.json"
CHECKPOINT = "research/math-fleet/workers/w843/verification/analytic-complete-47722743205/verified.json"


def api(path, data=None, method="GET"):
    command = ["gh", "api", "--method", method, "repos/" + REPO + "/" + path]
    payload = None
    if data is not None:
        command.extend(["--input", "-"])
        payload = json.dumps(data).encode()
    return json.loads(subprocess.check_output(command, input=payload))


def read(head, path):
    meta = api("contents/" + path + "?ref=" + head)
    raw = base64.b64decode(meta["content"])
    assert git_blob(raw) == meta["sha"]
    return raw, meta["sha"]


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def head(branch):
    return api("git/ref/heads/" + branch)["object"]["sha"]


def renew():
    source = os.environ["GITHUB_SHA"]
    checked, checked_blob = read(source, CHECKPOINT)
    if checked_blob != "17876e2463d293a5363a1e1236cba99d9f42d83c":
        raise ValueError("the original accepted analytic checkpoint differs")
    facts = json.loads(checked)
    if (facts["status"] != "KERNEL_ACCEPTED_50_MODULES"
            or facts["run"] != 47722743205
            or facts["original"]["sha256"] != "a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee"
            or len(facts["modules"]) != 50
            or any(m["exit"] != 0 for m in facts["modules"])
            or not {"Fleet687.ClassicalGap.registered_gap",
                    "Fleet687.ClassicalGap.registered_mass"} <= facts["axiom_audits"].keys()
            or any(set(v) - {"propext", "Classical.choice", "Quot.sound"}
                   for v in facts["axiom_audits"].values())):
        raise ValueError("incorrect accepted analytic milestone")
    now = dt.datetime.now(dt.UTC)
    h, old, main = head("agent-operations"), head("math-fleet-control"), head("main")
    before, blob = read(h, MODERN)
    legacy, oldblob = read(old, LEGACY)
    planner, planner_blob = read(main, "tools/agent_claims.py")
    key = "lefttosolve:" + TASK
    registry = json.loads(before)
    target = registry["tasks"][key]
    if target["run_id"] != RUN or target["generation"] != 5 or target["phase"] != "work":
        raise ValueError("ownership or phase changed")
    expires = dt.datetime.fromisoformat(target["expires_at"])
    if expires <= now:
        raise ValueError("the observed claim has expired")
    # A separate session may have completed the same renewal while this run was queued.
    if expires - now > dt.timedelta(minutes=60):
        return {"status": "live renewal already sufficient", "expires_at": target["expires_at"], "head": h}
    action = {"op": "heartbeat", "track": "lefttosolve", "task": TASK, "run_id": RUN,
              "generation": 5, "now": now.isoformat(timespec="seconds").replace("+00:00", "Z"),
              "checkpoint": {"commit": source, "path": CHECKPOINT}}
    with tempfile.TemporaryDirectory() as tmp:
        dest = Path(tmp)
        for name, raw in [("agent_claims.py",planner),("modern.json",before),("legacy.json",legacy),
                          ("action.json",json.dumps(action).encode())]:
            (dest/name).write_bytes(raw)
        cmd = ["python3","agent_claims.py","--state","modern.json","--action","action.json",
               "--head",h,"--blob",blob,"--legacy-state","legacy.json","--legacy-head",old,
               "--legacy-blob",oldblob]
        plan = json.loads(subprocess.check_output(cmd, cwd=dest))
    assert plan["changed"] and plan["status"] == "heartbeat" and plan["run_id"] == RUN
    assert plan["task"] == key and plan["generation"] == 5 and plan["expected_head"] == h
    assert plan["expected_blob"] == blob and plan["legacy_head"] == old
    raw = plan["content"].encode()
    assert git_blob(raw) == plan["new_blob"]
    after = json.loads(raw)
    if registry["tasks"].keys() != after["tasks"].keys():
        raise ValueError("planner changed the task inventory")
    if any(after["tasks"][k] != v for k,v in registry["tasks"].items() if k != key):
        raise ValueError("planner changed another task")
    expected = after["tasks"][key]
    assert expected["run_id"] == RUN and expected["checkpoint"] == action["checkpoint"]
    assert expected["generation"] == 5 and expected["phase"] == "work"
    fresh = api("git/blobs",{"encoding":"base64","content":base64.b64encode(raw).decode()},"POST")
    assert fresh["sha"] == plan["new_blob"]
    root = api("git/commits/" + h)["tree"]["sha"]
    tree = api("git/trees",{"base_tree":root,"tree":[{"path":MODERN,"type":"blob","mode":"100644","sha":fresh["sha"]}]},"POST")["sha"]
    commit = api("git/commits",{"tree":tree,"parents":[h],"message":"Renew the verified W843 Erdős 687(iii) generation-5 claim"},"POST")["sha"]
    if head("agent-operations") != h or head("math-fleet-control") != old:
        raise RuntimeError("registry changed before the guarded update")
    # A sibling commit landing after the preceding read makes this update non-fast-forward.
    changed = api("git/refs/heads/agent-operations", {"sha":commit,"force":False}, "PATCH")
    assert changed["object"]["sha"] == commit
    current = head("agent-operations")
    actual, _ = read(current, MODERN)
    if json.loads(actual)["tasks"][key] != expected:
        raise RuntimeError("concurrent update changed the target after the guarded commit")
    return {"status":"heartbeat","old_head":h,"commit":commit,"readback":current,"task":key,
            "generation":5,"planner_blob":planner_blob,"legacy_head":old,"expires_at":expected["expires_at"]}


if __name__ == "__main__":
    for attempt in range(3):
        try:
            receipt = renew()
            print(json.dumps(receipt, sort_keys=True))
            break
        except RuntimeError as error:
            if attempt == 2 or "registry changed before" not in str(error):
                raise
            time.sleep(attempt + 1)
