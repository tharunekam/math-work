"""Retain the original mixed-verdict Lean evidence, strictly by Actions run, source commit and ZIP digest."""
from hashlib import sha1, sha256
from io import BytesIO
import json
from pathlib import Path
from runpy import run_path
import subprocess
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
PREFIX = "research/math-fleet/workers/w843/verification/originals/"


def preserve_one(row, tools):
    gh = tools["gh"]
    original = gh("actions/runs/"+str(row["run"]))
    if (original["status"], original["conclusion"], original["head_sha"], original["head_branch"]) != (
            "completed", row["status"], row["commit"], "research/math-fleet/w843"):
        raise ValueError("original job scope differs")
    route = "actions/artifacts/"+str(row["artifact"])
    obj = gh(route)
    if (obj["workflow_run"]["id"],obj["workflow_run"]["head_sha"],obj["name"],obj["size_in_bytes"],obj["digest"]) != (
            row["run"],row["commit"],row["name"],row["bytes"],row["digest"]):
        raise ValueError("original artifact identity differs")
    packet = subprocess.check_output(["gh","api","repos/"+tools["REPO"]+"/"+route+"/zip"])
    if len(packet) != row["bytes"] or "sha256:"+sha256(packet).hexdigest() != row["digest"]:
        raise ValueError("original archive bytes differ")
    with ZipFile(BytesIO(packet)) as archive:
        paths = [item.filename for item in archive.infolist() if not item.is_dir()]
        if (len(set(paths)) != len(paths) or not paths or archive.testzip() is not None
                or not any(name.endswith(".json") for name in paths)):
            raise ValueError("incomplete or invalid original archive")
    dest = PREFIX+str(row["run"])+"/"+str(row["artifact"])+".zip"
    receipt = tools["preserve"](packet,row["artifact"],dest,"Erdos687: preserve original Lean archive "+str(row["artifact"]))
    print(json.dumps({**row,"path":dest,"member_count":len(paths),"receipt":receipt},sort_keys=True),flush=True)


def main():
    manifest = json.loads((HERE/"analytical-originals.json").read_bytes())
    helper = HERE/"archive_worker_receipt.py"
    raw = helper.read_bytes()
    if sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != manifest["archive_writer_blob"]:
        raise ValueError("guarded worker-branch writer differs")
    tools = run_path(str(helper))
    failures = []
    for row in manifest["runs"]:
        try:
            preserve_one(row,tools)
        except (OSError,RuntimeError,ValueError,subprocess.CalledProcessError) as problem:
            failures.append({"run":row["run"],"error":str(problem)})
    if failures:
        raise RuntimeError(json.dumps(failures))


if __name__ == "__main__":
    main()
