"""Pinned selective-import replay for the exact binary-warp proof files and the six registered-family, parity and injectivity declarations."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
work = root / "work"
mathlib = root / "mathlib"
output = root / "receipts"
output.mkdir(exist_ok=True)
stdlib = ["Mathlib.Algebra.BigOperators.Intervals","Mathlib.Algebra.BigOperators.Ring.Finset","Mathlib.Algebra.Order.BigOperators.Group.Finset","Mathlib.Data.Finset.Card","Mathlib.Data.Finset.Union","Mathlib.Data.Finset.Prod","Mathlib.Data.Fintype.EquivFin","Mathlib.Order.Interval.Finset.Nat"]
targets = {
    "SquareDissectionWarp": [
        "OblongPacking.binary_perturbation_tiles",
        "OblongPacking.oneWarpChange_iff_odd",
        "OblongPacking.odd_endpoints_of_consecutive"
    ],
    "DuijvestijnWarp": [
        "OblongPacking.Duijvestijn112.tiles_all_scales",
        "OblongPacking.Duijvestijn112.largest_label",
        "OblongPacking.Duijvestijn112.scale_labels_injective"
    ]
}
statement_module = "OMAStatements.S_mo_314229"
source_dir = work / "research/math-fleet/workers/w101/packing/prefix-macro"
statement = root / "canonical/statements/mo-314229.lean"
geometry = work / "research/math-fleet/workers/w101/packing/n51-diagonal/binary-squared-square-families-21-24.json"
assert hashlib.sha1(b"blob "+str(geometry.stat().st_size).encode()+b"\0"+geometry.read_bytes()).hexdigest() == "b5f666e729208a03623f2b1f9816dd53fc887446"
concrete = (source_dir / "DuijvestijnWarp.lean").read_text()
rows = json.loads(geometry.read_text())["families"][0]["deltas"]
positions = {int(k): (int(x),int(y)) for k,x,y in re.findall(r"^  \| (\d+) => \((\d+),(\d+)\)$", concrete, re.M)}
assert positions == {k: (x,y) for k,x,y,*_ in rows} and len(positions) == 21
for i, axis in enumerate(("xBit","yBit")):
    bits = set()
    for k,x,y,bx,by,dx,dy in rows:
        a,o,d = ((x,bx,dx),(y,by,dy))[i]
        for coord,value in ((a,o),(a+k,o+d)):
            if value == 1:
                bits.add(coord)
    match = re.search("def "+axis+r" .*?\{([\d,]+)\}",concrete)
    assert match and bits == set(map(int,match[1].split(",")))

order = []
deps = {}
hashes = {}
replaced = []

def copy(name, path):
    data = path.read_bytes()
    hashes[name] = hashlib.sha256(data).hexdigest()
    lines = data.decode().splitlines(keepends=True)
    targeted = []
    external = []
    for line in lines:
        match = re.fullmatch(r"import\s+([\w.]+)\s*",line)
        if match:
            dependency = match[1]
            if dependency == "Mathlib":
                replaced.append(name)
                targeted.extend("import "+m+"\n" for m in stdlib)
                continue
            if (source_dir/(dependency+".lean")).exists():
                external.append(dependency)
            if dependency == statement_module:
                external.append(statement_module)
        targeted.append(line)
    target = mathlib.joinpath(*name.split(".")).with_suffix(".lean")
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text("".join(targeted))
    deps[name] = external

def visit(name):
    if name in order:
        return
    copy(name,statement if name==statement_module else source_dir/(name+".lean"))
    for child in deps[name]:
        visit(child)
    order.append(name)

for module in targets:
    visit(module)
if sys.argv[1] == "prepare":
    (mathlib/"selective-modules.txt").write_text("\n".join(stdlib)+"\n")
    print("Exact copied modules and import headers narrowed from Mathlib:",order,replaced)
    sys.exit(0)

logs = {}
status = {}
axioms = {}
def run(cmd):
    proc = subprocess.run(cmd,cwd=mathlib,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=250)
    print("$ "+" ".join(cmd),flush=True)
    print(proc.stdout,flush=True)
    return {"command":cmd,"stdout":proc.stdout,"exit_code":proc.returncode}

for name in order:
    if any(status.get(d)!="pass" for d in deps[name]):
        status[name] = "blocked"
        continue
    basename="/".join(name.split("."))
    olean=".lake/build/lib/lean/"+basename+".olean"
    (mathlib/olean).parent.mkdir(parents=True,exist_ok=True)
    rec=run(["lake","env","lean","-j1","-o",olean,basename+".lean"])
    logs[name]=rec
    if name==statement_module:
        bad=rec["exit_code"] or "error:" in rec["stdout"]
    else:
        bad=rec["exit_code"] or re.search(r"\b(?:error|warning):|sorryAx",rec["stdout"])
    status[name]="failed" if bad else "pass"
for name, names in targets.items():
    if status[name]!="pass":
        continue
    audit=mathlib/"SelectiveAudit.lean"
    audit.write_text("import "+name+"\n"+"".join("#print axioms "+n+"\n" for n in names))
    result=run(["lake","env","lean","-j1",audit.name])
    axioms[name]=result
    for n in names:
        h=re.search(re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",result["stdout"])
        free=("'"+n+"' does not depend on any axioms") in result["stdout"]
        if result["exit_code"] or (not free and (not h or not set(h[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"})):
            status[name]="failed audit"
def git(path,*args):
    return subprocess.check_output(["git","-C",str(path),*args],text=True).strip()
receipt={"worker_revision":git(work,"rev-parse","HEAD"),"mathlib":git(mathlib,"rev-parse","HEAD"),
    "kernel":subprocess.check_output(["lake","env","lean","--version"],cwd=mathlib,text=True).strip(),
    "scope":"the exact binary-warp proof files and the six registered-family, parity and injectivity declarations","changed_headers_only":replaced,"replacement_imports":stdlib,
    "original_sha256":hashes,"status":status,"logs":logs,"axioms":axioms,
    "run":os.environ["GITHUB_RUN_ID"]}
(output/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print("SELECTIVE_SUMMARY",json.dumps(status),flush=True)
sys.exit(0 if all(v=="pass" for v in status.values()) else 1)
