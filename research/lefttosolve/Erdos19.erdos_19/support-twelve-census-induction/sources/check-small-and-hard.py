"""Replay the small-rank reduction and all 1,036 original lower hard tables on Lean."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess

ROOT = Path("research/lefttosolve/Erdos19.erdos_19")
WORKER = Path("worker/research/math-fleet/workers/w9061618/research")
SOURCES = ROOT/"support-twelve-census-induction/sources"
BANK = Path("lower")/ROOT/"lower-palette-census/original"
STAGE = Path("evidence")
STAGE.mkdir(exist_ok=True)
kernel = Path(os.environ["KERNEL"]).resolve()
old = Path("checker")/ROOT/"complete-palette-verification/complete-palette.py"
compile_module = runpy.run_path(str(old))["compile_module"]
report = []
done = set()
local = {"E19PalettePigeonhole":SOURCES, "E19PaletteTransport":ROOT/"palette-transport",
         "E19HardTwelveJoin":SOURCES}

def compile_source(name):
    if name in done:
        return
    path = local.get(name, WORKER)/(name+".lean")
    source = path.read_bytes()
    for required in re.findall(rb"(?m)^import (E19\w+)\s*$", source):
        compile_source(required.decode())
    (STAGE/(name+".lean")).write_bytes(source)
    report.append(compile_module(kernel,STAGE,STAGE,name))
    done.add(name)

def generated(name, body):
    (STAGE/(name+".lean")).write_text("\n".join(body)+"\n")
    report.append(compile_module(kernel,STAGE,STAGE,name))

def join(names):
    if len(names) == 1:
        return names[0]+".rows",names[0]+".checked"
    split = len(names)//2
    a,lower = join(names[:split])
    b,upper = join(names[split:])
    return "("+a+" ++ "+b+")","(E19HardTwelveJoin.append "+lower+" "+upper+")"

compile_source("E19PalettePigeonhole")
compile_source("E19HardTwelveJoin")
identity = json.loads((BANK/"manifest.json").read_bytes())
totals = {}
roots = []
for rank in range(6,10):
    data = (BANK/("rank-"+str(rank)+"-twelve-color-bank.ndjson")).read_bytes()
    expected = identity[str(rank)]["original"]
    assert sha256(data).hexdigest() == expected["bank_sha256"]
    bank = [json.loads(line) for line in data.splitlines()]
    assert len(bank) == expected["twelve_color_tables"]
    names = []
    for i in range(0,len(bank),24):
        name = f"E19TwelveTable{rank}Page{i}"
        terms = ["  ("+json.dumps(masks,separators=(",",":"))+","+code+")" for masks,code in bank[i:i+24]]
        generated(name,["import E19HardTwelveJoin","","namespace "+name,
            "set_option maxRecDepth 120000","set_option maxHeartbeats 0",
            "def rows : List (List Nat × Nat) := [",",\n".join(terms),"]",
            "theorem checked : E19HardTwelveJoin.Verified rows :=",
            "  E19HardTwelveJoin.of_all (E19Packed.Fast.all_good 12 rows (by decide +kernel))",
            "end "+name,"#print axioms "+name+".checked"])
        names.append(name)
    name = "E19LowerHardRank"+str(rank)
    rows,proof = join(names)
    generated(name,["import E19HardTwelveJoin",*["import "+x for x in names],"","namespace "+name,
        "def rows : List (List Nat × Nat) := "+rows,"theorem checked : E19HardTwelveJoin.Verified rows := "+proof,
        "end "+name,"#print axioms "+name+".checked"])
    roots.append(name)
    totals[rank] = {"tables":len(bank),"assignments":expected["block_assignments"],"verified":name+".checked"}
name = "E19AllLowerHardTwelve"
rows,proof = join(roots)
generated(name,["import E19HardTwelveJoin",*["import "+x for x in roots],"","namespace "+name,
    "def rows : List (List Nat × Nat) := "+rows,"theorem checked : E19HardTwelveJoin.Verified rows := "+proof,
    "end "+name,"#print axioms "+name+".checked"])
assert sum(t["tables"] for t in totals.values())==1036
assert sum(t["assignments"] for t in totals.values())==58806
(STAGE/"whole-receipt.json").write_text(json.dumps({"checked_commit":os.environ["GITHUB_SHA"],
    "worker":"85bd415955218ddb32cb239b6564db29f03a4f6e","bank":"72dcb59b57adc64d1d728485c065d18789731e6c",
    "checker":"80894aaf05408c113f102beb9e2916c0d7beb0e0",
    "version":subprocess.check_output([str(kernel),"--version"],text=True).strip(),
    "ranks":totals,"modules":report},indent=2)+"\n")
print("1036 lower hard completions and 58806 assignments checked at twelve colors.",flush=True)
