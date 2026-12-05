"""Renew the existing W241 generation-2 claim using the current official planner."""
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

REPO = "tharunekam/math-work"
TASK = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2"
RUN = "w241-erdos107-resume-h2"
MODERN = "research/agent-operations/CONTROL.json"
LEGACY = "research/math-fleet/CONTROL.json"
CHECKPOINT = "research/math-fleet/workers/w241/receipts/clean/group0.json"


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
    files = [
        (0, 15936907580, "6405a2f55bd6905d9752090ce7a16b11fb419262f0363bcc54cbf52f7a8cb0f4"),
        (1, 15936633427, "f18785b40227179c83d89e415e21a53ba03d8fb745d1a759f8f7437074cbc487"),
        (2, 15936392987, "2c3a000a59b9449e1976af91aa4730b75a828e1d9ed4bb00da5bf39b54975f22"),
    ]
    for group, artifact, digest in files:
        saved, _ = read(source, CHECKPOINT.replace("group0.json", f"group{group}.json"))
        receipt = json.loads(saved)
        if not (receipt["accepted"] and receipt["exit_code"] == 0 and
                receipt["workflow_run"] == 47521300367 and receipt["artifact_id"] == artifact and
                receipt["source_sha256"] == digest and receipt["verdict"]["verdict"] == "accepted" and
                receipt["clean_commit"] == "592e99493217be7698e0f093a2a849506065e164" and
                receipt["clean_tree"] == "b791eaefc53c7872783357d143e54813582cb0c4" and
                receipt["stored_zip_complete"] and receipt["archive_sha256"] == receipt["stored_zip_sha256"]):
            raise ValueError("clean checker evidence differs for group " + str(group))
    now = dt.datetime.now(dt.UTC)
    h, old, main = head("agent-operations"), head("math-fleet-control"), head("main")
    before, blob = read(h, MODERN)
    legacy, oldblob = read(old, LEGACY)
    planner, planner_blob = read(main, "tools/agent_claims.py")
    key = "lefttosolve:" + TASK
    registry = json.loads(before)
    target = registry["tasks"][key]
    if target["run_id"] != RUN or target["generation"] != 2 or target["phase"] != "work":
        raise ValueError("ownership or phase changed")
    expires = dt.datetime.fromisoformat(target["expires_at"])
    if expires <= now:
        raise ValueError("the observed claim has expired")
    # A separate session may have completed the same renewal while this run was queued.
    if expires - now > dt.timedelta(minutes=60):
        return {"status": "live renewal already sufficient", "expires_at": target["expires_at"], "head": h}
    action = {"op": "heartbeat", "track": "lefttosolve", "task": TASK, "run_id": RUN,
              "generation": 2, "now": now.isoformat(timespec="seconds").replace("+00:00", "Z"),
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
    assert plan["task"] == key and plan["generation"] == 2 and plan["expected_head"] == h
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
    assert expected["generation"] == 2 and expected["phase"] == "work"
    fresh = api("git/blobs",{"encoding":"base64","content":base64.b64encode(raw).decode()},"POST")
    assert fresh["sha"] == plan["new_blob"]
    root = api("git/commits/" + h)["tree"]["sha"]
    tree = api("git/trees",{"base_tree":root,"tree":[{"path":MODERN,"type":"blob","mode":"100644","sha":fresh["sha"]}]},"POST")["sha"]
    commit = api("git/commits",{"tree":tree,"parents":[h],"message":"Renew the verified W241 H2 generation-2 claim"},"POST")["sha"]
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
            "generation":2,"planner_blob":planner_blob,"legacy_head":old,"expires_at":expected["expires_at"]}


if __name__ == "__main__":
    print(json.dumps(renew(), sort_keys=True))
