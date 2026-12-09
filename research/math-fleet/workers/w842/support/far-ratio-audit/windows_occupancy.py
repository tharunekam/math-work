"""Compile the independent discrete occupancy comparison and audit it from a fresh process."""
from pathlib import Path
import hashlib
import json
import os
import re
import runpy
import subprocess

ROOT = Path.cwd().resolve()
RESULT = ROOT / "result"
RESULT.mkdir(exist_ok=True)
HERE = Path(__file__).resolve().parent
LOADER = ROOT / "loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"

def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

assert blob(LOADER.read_bytes()) == "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f"
api = runpy.run_path(str(LOADER))
api["TEMP"].mkdir(exist_ok=True)
lean = api["toolchain"]()
env = dict(os.environ)
env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
env["LEAN_PATH"] = str(RESULT)
version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
assert "4.33.1" in version and api["KERNEL"] in version
source = (HERE / "ForwardOccupancy.lean").read_bytes()
assert not re.search(rb"\b(?:axiom|sorry|admit|unsafe|native_decide|implemented_by)\b", source)
(RESULT / "ForwardOccupancy.lean").write_bytes(source)
(RESULT / "Audit.lean").write_text("import ForwardOccupancy\n#print axioms Erickson.Occupancy.step\n", encoding="utf-8")
receipt = dict(worker_commit=os.environ["GITHUB_SHA"], version=version, asset=api["ASSET"],
               git_blob=blob(source), sha256=hashlib.sha256(source).hexdigest(), commands=[], passed=False)
for args in (["-DwarningAsError=true", "-o", "ForwardOccupancy.olean", "ForwardOccupancy.lean"], ["Audit.lean"]):
    cmd = [str(lean), "-j2", *args]
    p = subprocess.run(cmd, cwd=RESULT, env=env, capture_output=True, text=True, encoding="utf-8", timeout=1300)
    receipt["commands"].append(dict(cmd=cmd,status=p.returncode,stdout=p.stdout,stderr=p.stderr))
    (RESULT / "receipt.json").write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    print(p.stdout, p.stderr, flush=True)
    p.check_returncode()
    if p.stderr:
        raise RuntimeError(p.stderr)
    report = api["axioms"](p.stdout, "Erickson.Occupancy.step")
    assert set(report) <= {"propext","Classical.choice","Quot.sound"}
receipt["passed"] = True
receipt["olean_sha256"] = api["digest"](RESULT / "ForwardOccupancy.olean")
(RESULT / "receipt.json").write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
