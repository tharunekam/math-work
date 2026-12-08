"""Rebuild the modular small-step exclusion with the pinned Lean and Mathlib project."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--math-work", type=Path, required=True)
parser.add_argument("--formal", type=Path, required=True)
parser.add_argument("--out", type=Path, required=True)
parser.add_argument("--lean", default="lean")
parser.add_argument("--grouped-rows", action="store_true", help="compile each row's six declarations together")
args = parser.parse_args()
root, formal, out = (p.resolve() for p in (args.math_work, args.formal, args.out))
base = root / "research/math-fleet/workers/w47/runs/a154258"
long = base / "analysis/fibonacci-offset-collisions/long-progressions"
maximum = long / "maximum-common-prime"
local = maximum / "modular-small"
build = out / "modules"
receipts = out / "receipts"
build.mkdir(parents=True, exist_ok=True)
receipts.mkdir(parents=True, exist_ok=True)
def head(p):
    return subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"],text=True).strip()
assert head(formal) == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert head(formal/".lake/packages/mathlib") == "0df444a360eaa60ab8c11dca51a86af692955474"
version = subprocess.check_output([args.lean,"--version"],text=True).strip()
assert "version 4.33.1," in version
for generator in ["generate_tables.py","generate_rows.py"]:
    subprocess.run([sys.executable,str(local/generator),str(build)],check=True)
if args.grouped_rows:
    subprocess.run([sys.executable,str(local/"group_rows.py"),str(build)],check=True)
parents = [base/"shift-difference/NearDifference.lean",base/"analysis/PatternReduction.lean",
           long/"SeparatedProgressions.lean",maximum/"SevenRectangle.lean",
           maximum/"all-positive/PositiveRectangle.lean"]
endpoints = ["PositiveSmallComplete","SevenSmallComplete"]
files = parents + [local/(m+".lean") for m in ["PositiveMaskSound","PositiveMaskSlices",*endpoints]]
for f in files:
    shutil.copyfile(f,build/f.name)
sequence = [f.stem for f in parents]+[f"PositiveMaskBucket{i:02}" for i in range(17)]+[f"PositiveMaskWord{k}" for k in range(1,7)]+["PositiveMaskData","PositiveMaskSound","PositiveMaskSlices"]
for i in range(91):
    if not args.grouped_rows:
        sequence.extend(f"PositiveMaskR{i:02}C{j}" for j in range(6))
    sequence.append(f"PositiveMaskRow{i:02}")
    if i%7 == 6:
        sequence.append(f"PositiveSmall{i//7:02}")
sequence += endpoints
cache = [build, formal/".lake/build/lib/lean",
         *[pkg/".lake/build/lib/lean" for pkg in sorted((formal/".lake/packages").iterdir()) if pkg.is_dir()]]
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,cache)),LEAN_NUM_THREADS="1")
allow={"propext","Classical.choice","Quot.sound"}
for m in sequence:
    f=build/(m+".lean")
    source=f.read_bytes()
    assert not re.search(rb"\b(sorry|admit|axiom|native_decide)\b",source)
    cmd=[args.lean,"-j1","-DwarningAsError=true","-o",m+".olean",m+".lean"]
    r=subprocess.run(cmd,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    receipt={"module":m,"source_sha256":hashlib.sha256(source).hexdigest(),"command":cmd,"exit":r.returncode,
             "stdout":r.stdout,"version":version}
    (receipts/(m+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    if r.returncode:
        sys.exit(f"{m}: {r.stdout}")
    printed=re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",r.stdout,re.S)
    for name in re.findall(rb"^#print axioms\s+(\w+)\s*$",source,re.M):
        hits=[v for n,v in printed if n.split(".")[-1]==name.decode()]
        assert len(hits)==1 and {a.strip() for a in hits[0].split(",") if a.strip()}<=allow
    if m.startswith("PositiveSmall") or m in endpoints:
        print(m,"passed",flush=True)
result={"source":head(root),"formal_conjectures":head(formal),"mathlib":head(formal/".lake/packages/mathlib"),
        "lean":version,"modules":len(sequence),"endpoints":endpoints,"exit":0}
(out/"summary.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result))
