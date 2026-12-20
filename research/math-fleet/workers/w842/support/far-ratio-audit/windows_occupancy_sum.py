"""Replay the pinned verified predecessor, then compile and re-import the interval module."""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import subprocess

HERE = Path(__file__).resolve().parent
old = runpy.run_path(str(HERE / "windows_occupancy.py"))
RESULT, lean, env, api, blob = (old[k] for k in ("RESULT","lean","env","api","blob"))
assert blob((HERE / "ForwardOccupancy.lean").read_bytes()) == "3e08924790266bd22256ed92febdaca13b71b930"
source = (HERE / "OccupancySum.lean").read_bytes()
assert not re.search(rb"\b(?:axiom|sorry|admit|unsafe|native_decide|implemented_by)\b", source)
(RESULT / "OccupancySum.lean").write_bytes(source)
decls = ["Erickson.Occupancy.sum_step", "Erickson.Occupancy.weighted_interval"]
(RESULT / "AuditSum.lean").write_text("import OccupancySum\n"+"".join("#print axioms "+d+"\n" for d in decls),encoding="utf-8")
receipt = dict(worker_commit=os.environ["GITHUB_SHA"],version=old["version"],git_blob=blob(source),
               sha256=hashlib.sha256(source).hexdigest(),commands=[],passed=False)
for args in (["-DwarningAsError=true","-o","OccupancySum.olean","OccupancySum.lean"],["AuditSum.lean"]):
    cmd = [str(lean), "-j2", *args]
    proc = subprocess.run(cmd,cwd=RESULT,env=env,capture_output=True,text=True,encoding="utf-8",timeout=1300)
    receipt["commands"].append(dict(cmd=cmd,status=proc.returncode,stdout=proc.stdout,stderr=proc.stderr))
    (RESULT / "sum-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
    print(proc.stdout,proc.stderr,flush=True)
    proc.check_returncode()
    assert not proc.stderr
    for d in decls:
        assert set(api["axioms"](proc.stdout,d)) <= {"propext","Classical.choice","Quot.sound"}
receipt["passed"] = True
receipt["olean_sha256"] = api["digest"](RESULT / "OccupancySum.olean")
(RESULT / "sum-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
