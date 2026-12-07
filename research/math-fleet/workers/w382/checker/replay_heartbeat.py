"""Run the official unmodified planner on the archived input and prove Git-blob equality."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

def git(*args):
    return subprocess.check_output(["git",*args])

def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def check(path):
    receipt=json.loads(path.read_bytes())
    if "before" in receipt:
        receipt.update(planner_source=receipt["planner_blob"],expected_head=receipt["before"],expected_blob=receipt.get("old_blob", receipt.get("prior_blob")),commit=receipt["after"])
    planner=Path("tools/agent_claims.py").resolve()
    assert blob(planner.read_bytes())==receipt["planner_source"]
    modern="research/agent-operations/CONTROL.json"
    legacy="research/math-fleet/CONTROL.json"
    for sha in (receipt["expected_head"],receipt["legacy_head"],receipt["commit"]):
        git("fetch","--depth=1","--filter=blob:none","origin",sha)
    before=git("show",receipt["expected_head"]+":"+modern)
    earlier=git("show",receipt["legacy_head"]+":"+legacy)
    after=git("show",receipt["commit"]+":"+modern)
    assert blob(before)==receipt["expected_blob"] and blob(earlier)==receipt["legacy_blob"]
    assert blob(after)==receipt["new_blob"]
    with TemporaryDirectory() as directory:
        work=Path(directory)
        (work/"before").write_bytes(before);(work/"legacy").write_bytes(earlier)
        (work/"action").write_text(json.dumps(receipt["action"]))
        command=[sys.executable,str(planner),"--state","before","--head",receipt["expected_head"],
                 "--blob",receipt["expected_blob"],"--legacy-state","legacy","--legacy-head",receipt["legacy_head"],
                 "--legacy-blob",receipt["legacy_blob"],"--action","action"]
        original=json.loads(subprocess.check_output(command,cwd=work))
    assert original["changed"] and original["status"]==receipt["action"]["op"]
    assert original["new_blob"]==receipt["new_blob"] and original["content"].encode()==after
    summary=dict(exit_status=0,planner=receipt["planner_source"],commit=receipt["commit"],
                 new_blob=original["new_blob"],operation=original["status"],expires_at=original["expires_at"],byte_equal=True,
                 command=[Path(arg).name if Path(arg).is_absolute() else arg for arg in command])
    return summary

root=Path(__file__).resolve().parent
records={}
for path in sorted([*root.glob("guarded-heartbeat*.json"), *root.glob("guarded-43100*.json")]):
    result=check(path)
    records[result["commit"]]=result
Path("official-replay.json").write_text(json.dumps(records,indent=2)+"\n")
print(json.dumps(records,indent=2))
