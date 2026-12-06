"""Check the six consecutive-shift modules using the actual pinned Windows Lean executable."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

sys.stdout.reconfigure(encoding="utf-8", errors="backslashreplace")
sys.stderr.reconfigure(encoding="utf-8", errors="backslashreplace")

project = Path(os.environ["GITHUB_WORKSPACE"])
repo = project / "evidence"
out = Path(os.environ["RUNNER_TEMP"]) / "five-windows"
out.mkdir(exist_ok=True)
prefix = "research/math-fleet/workers/w47/runs/a154258/analysis/consecutive-shifts-lean/"
lean = subprocess.check_output(["elan", "which", "lean"], text=True).strip()
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
head = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD"],text=True).strip()
receipt = out / "receipt.json"
key = sys.argv[1]

if key == "core":
    modules = ["FiveCensus"]
    data = {"source":head,"lean":version,"modules":{}}
else:
    assert key in ("mathlib", "four")
    modules = ["FiveFinite","FiveSeparation","FiveOffsets","FivePacking","FiveGlobal"]
    if key == "four":
        modules = ["FiveFinite","FourFinite","FiveSeparation","FiveOffsets","FivePacking","NearDifference","PatternReduction","FourLarge","FourClassification","FiveGlobal","LargestWitnessRuns","FourTwinPrimes","FourPrimeFibers"]
    data = json.loads(receipt.read_text(encoding="utf-8"))
    assert data["source"] == head and data["modules"]["FiveCensus"]["clean"]
    mathlib = project / "formal/.lake/packages/mathlib"
    data["mathlib"] = subprocess.check_output(["git","-C",str(mathlib),"rev-parse","HEAD"],text=True).strip()
    assert data["mathlib"] == "0df444a360eaa60ab8c11dca51a86af692955474"

os.environ["LEAN_PATH"] = str(out) + os.pathsep + os.environ.get("LEAN_PATH","")
for name in modules:
    rel = prefix + name + ".lean"
    if name == "NearDifference":
        rel = "research/math-fleet/workers/w47/runs/a154258/shift-difference/NearDifference.lean"
    elif name == "PatternReduction":
        rel = "research/math-fleet/workers/w47/runs/a154258/analysis/PatternReduction.lean"
    sha = subprocess.check_output(["git","-C",str(repo),"rev-parse","HEAD:"+rel],text=True).strip()
    src = subprocess.check_output(["git","-C",str(repo),"cat-file","blob",sha])
    assert hashlib.sha1(b"blob "+str(len(src)).encode()+b"\0"+src).hexdigest() == sha
    assert not re.search(rb"\b(?:sorry|admit|axiom|native_decide)\b",src)
    path = out / (name+".lean")
    path.write_bytes(src)
    obj = out / (name+".olean")
    command = [lean,"-j1","-DautoImplicit=false","--root="+str(out),"-o",str(obj),str(path)]
    print("BEGIN",name,sha,flush=True)
    proc = subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=420)
    stdout = proc.stdout.decode("utf-8",errors="replace")
    clean = proc.returncode==0 and obj.exists() and obj.stat().st_size>0 and not re.search(r"\b(?:error|warning)(?:\([^)]*\))?:|sorryAx",stdout)
    data["modules"][name] = {"blob":sha,"command":command,"exit":proc.returncode,"stdout":stdout,"clean":clean}
    receipt.write_text(json.dumps(data,indent=2)+"\n",encoding="utf-8")
    print("KERNEL",name,sha,proc.returncode,clean,flush=True)
    print(stdout,flush=True)
    if proc.returncode or not obj.exists() or obj.stat().st_size == 0:
        sys.exit(1)

if any(not result["clean"] for result in data["modules"].values()):
    sys.exit(1)
