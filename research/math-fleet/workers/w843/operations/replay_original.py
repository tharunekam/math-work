"""Replay the archived W843 heartbeat through an unchanged, immutable official planner."""
import base64
from hashlib import sha1
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
REPO="tharunekam/math-work"


def original(ref,path,expected):
    call=["gh","api",f"repos/{REPO}/contents/{path}?ref={ref}"]
    data=json.loads(subprocess.check_output(call))
    raw=base64.b64decode(data["content"])
    actual=sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if actual!=expected or data["sha"]!=actual:raise ValueError("Git blob mismatch "+path)
    return raw


def compare(row):
    before=original(row["before"],"research/agent-operations/CONTROL.json",row["old_blob"])
    after=original(row["after"],"research/agent-operations/CONTROL.json",row["new_blob"])
    legacy=original(row["legacy_head"],"research/math-fleet/CONTROL.json",row["legacy_blob"])
    planner=original(row["planner_head"],"tools/agent_claims.py",row["planner_blob"])
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)
        for name,data in [("planner.py",planner),("state.json",before),("legacy.json",legacy),
                ("action.json",json.dumps(row["action"]).encode())]:
            (dest/name).write_bytes(data)
        cmd=[sys.executable,"-I","planner.py","--state","state.json","--action","action.json",
             "--head",row["before"],"--blob",row["old_blob"],"--legacy-state","legacy.json",
             "--legacy-head",row["legacy_head"],"--legacy-blob",row["legacy_blob"]]
        plan=json.loads(subprocess.check_output(cmd,cwd=dest))
    if not (plan["changed"] and plan["status"] == "heartbeat" and plan["generation"] == 5):
        raise ValueError("unexpected official planner result for " + row["after"])
    expected = plan["content"].encode()
    same_bytes = expected == after and plan["new_blob"] == row["new_blob"]
    same_state = json.loads(expected) == json.loads(after)
    if not same_bytes:
        exception = row.get("historical_serialization")
        known = (row["after"], row["new_blob"], plan["new_blob"])
        if (not same_state or known != ("87c9df2b7b40d4e45e6a0c62904a238904098a6e",
                "91e5fe6ef25124104f2515f4acf7aa03f2502453", "fb20f8e5e1e27bcce623c9ee2cb9c1a15fb96241")
                or exception != "unrelated preexisting object key order"):
            raise ValueError("unexpected original planner difference for " + row["after"])
    return {"before":row["before"],"after":row["after"],"observed_blob":row["new_blob"],
        "official_planner_blob":plan["new_blob"],"planner_source":row["planner_blob"],
        "byte_count":len(after),"same_content":same_bytes,"same_decoded_state":same_state,
        "lease":plan["expires_at"],"command":cmd}


if __name__=="__main__":
    receipt_name = sys.argv[1] if len(sys.argv) == 2 else "heartbeat-replay-2013.json"
    if Path(receipt_name).name != receipt_name:
        raise ValueError("receipt must be in the operations directory")
    data=json.loads((ROOT/receipt_name).read_bytes())
    print(json.dumps([compare(r) for r in data["transactions"]],indent=2))
