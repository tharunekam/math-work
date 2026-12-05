"""Replay the universal weighted bound, sharp torus and genuine orbit bridge."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess

root = Path.cwd()
formal = root / "formal"
source = root / "evidence" / os.environ["BRIDGE"] / "four-column"
results = root / "results"
allow = {"propext","Classical.choice","Quot.sound"}
checks = []
def run(args, filename):
    with (results / filename).open("wb") as out:
        code = subprocess.run(args, cwd=formal, stdout=out, stderr=subprocess.STDOUT).returncode
    output = (results / filename).read_text(errors="replace")
    print(output, flush=True)
    if code:
        raise SystemExit(code)
    return output

run(["lake","build","FormalConjectures.Other.Rule30"], "build.log")
for name in ["FourStrip","frequency/FourFrequency","frequency/FourPareto","frequency/RegisteredFourFrequency"]:
    path = source / (name+".lean")
    local = formal / path.name
    shutil.copyfile(path,local)
    shutil.copyfile(path,results/path.name)
    args = ["lake","env","lean","-j1","-DwarningAsError=true","-o",".lake/build/lib/lean/"+path.stem+".olean",path.name]
    output = run(args,path.stem+".log")
    expected = re.findall(r"^#print axioms (\S+)\s*$",path.read_text(),re.M)
    found = re.findall(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)",output)
    assert expected and [n for n,_ in found] == expected
    assert all(not a or set(a.split(", ")) <= allow for _,a in found)
    assert "error:" not in output and "warning:" not in output
    checks.append({"source":name+".lean","sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"command":args,"exit":0,"stdout":output})
(results/"receipt.json").write_text(json.dumps({"commit":os.environ["GITHUB_SHA"],"canonical":os.environ["CANONICAL"],
    "formal":os.environ["FORMAL"],"lean":(results/"lean-version.txt").read_text().strip(),"checks":checks,
    "scope":"Sharp weighted four-column bound and its lower bound conditional on single-center balance. The center frequency remains open."},indent=2)+"\n")
