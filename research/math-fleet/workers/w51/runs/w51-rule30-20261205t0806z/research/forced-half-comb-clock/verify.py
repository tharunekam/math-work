"""Run the official Lean 4.33.1 compiler on every dependency of the canonical forced-half comb certificate."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

STUDY = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
SHARED = "research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z/research/sharp-physical-density/verify.py"
SHARED_SHA = "9a24f629ffbda96b8c8a97d0d3ff657922bc9e99452affc8bef2c5f218e67afa"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def git_bytes(path):
    relative = path.relative_to(ROOT).as_posix()
    return subprocess.check_output(["git","cat-file","blob","HEAD:"+relative],cwd=ROOT)

def main():
    shared = git_bytes(ROOT/SHARED)
    if digest(shared) != SHARED_SHA:
        raise RuntimeError("Shared stock compiler driver changed")
    scope = {"__name__":"pinned_w51_stock_compiler","__file__":str(ROOT/SHARED)}
    exec(compile(shared,str(ROOT/SHARED),"exec"),scope)
    output = scope["OUT"]
    manifest = json.loads(git_bytes(STUDY/"manifest.json"))
    if len(sys.argv) == 2:
        exe = str(Path(sys.argv[1]).resolve())
        version = subprocess.check_output([exe,"--version"],text=True).strip()
        if scope["COMPILER"] not in version:
            raise RuntimeError(version)
        (output/"lean-version.txt").write_text(version+"\n",encoding="utf-8")
    else:
        exe = scope["compiler"]()
    (output/"source-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n",encoding="utf-8")
    verdict = {}
    for unit in manifest["modules"]:
        name = unit["name"]
        data = git_bytes(ROOT/unit["path"])
        if digest(data) != unit["sha256"] or len(data) != unit["bytes"]:
            raise RuntimeError("Source identity mismatch: "+name)
        if re.search(rb"\b(sorry|admit|axiom|sorryAx|native_decide|unsafe)\b",data):
            raise RuntimeError("Prohibited declaration or proof token: "+name)
        src = output/(name+".lean")
        src.write_bytes(data)
        imports = re.findall(r"^import (W51\w+)$",data.decode("utf-8"),re.M)
        blocked = [dep for dep in imports if not verdict.get(dep,False)]
        if blocked:
            scope["RECORDS"].append({"module":name,"accepted":False,"blocked_dependencies":blocked})
            scope["save"]()
            verdict[name] = False
            continue
        verdict[name] = scope["compile_module"](exe,name,unit["exports"],timeout=unit["timeout_seconds"])
    return 0 if verdict and all(verdict.values()) else 1

if __name__ == "__main__":
    sys.exit(main())
