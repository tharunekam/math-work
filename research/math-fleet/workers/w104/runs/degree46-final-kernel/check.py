"""Check one of the independently completed final four degree-46 slices in the canonical model."""
import csv
import hashlib
import json
import os
import runpy
import shutil
import subprocess
from pathlib import Path

root = Path(os.environ["GITHUB_WORKSPACE"])
packet = Path(__file__).resolve().parent
runs = packet.parent
classes = runs / "degree46-finished"
gold = runs / "gold-character/formal"
w23 = root / "evidence/research/math-fleet/workers/w23/runs/20261204-a401119/formal"
scratch = root / "degree46-lean-sources"
out = root / "degree46-kernel-results"
scratch.mkdir(exist_ok=True)
out.mkdir(exist_ok=True)
records = []
lean_env = dict(os.environ)
prior = [str(Path(x).resolve()) for x in lean_env.get("LEAN_PATH", "").split(os.pathsep) if x]
lean_env["LEAN_PATH"] = os.pathsep.join([str(scratch), *prior])
statement = root / "checker/statements/oeis-a401119.lean"
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(statement) == "dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737"
tower = runpy.run_path(str(classes / "verify_finished.py"))
n, q = 46, 2**23
order = 2**n-1
# beta = X+omega, where X generates the degree-23 polynomial basis.
beta = q+2
basis = {}
column = 1
def to_polynomial(x):
    result = 0
    while x:
        vector, polynomial = basis[x.bit_length()]
        x ^= vector
        result ^= polynomial
    return result
for i in range(n):
    value, polynomial = column, 1 << i
    while value:
        pivot = value.bit_length()
        if pivot not in basis:
            basis[pivot] = value, polynomial
            break
        vector, other = basis[pivot]
        value ^= vector
        polynomial ^= other
    assert value
    column = tower["tm"](column, beta)
red = to_polynomial(column)
assert len(basis) == n and to_polynomial(1) == 1
def mul(a,b):
    result = 0
    while b:
        if b & 1: result ^= a
        b >>= 1
        a <<= 1
        if a >> n: a ^= (1 << n) | red
    return result
def power(x,e):
    result = 1
    while e:
        if e & 1: result = mul(result,x)
        x = mul(x,x)
        e >>= 1
    return result
assert power(2,2**n) == 2
rows = []
idx = int(os.environ["W104_SLICE"])
expected = {20:22,21:23,22:23,23:24}
assert idx in expected
for idx in (idx,):
    table = classes / f"witnesses-{idx}.csv"
    tower["check"](classes / f"survivors-{idx}.csv",table)
    with table.open() as f:
        for r in csv.DictReader(f):
            d = int(r["d"])
            b = to_polynomial(int(r["output"]))
            xs = [to_polynomial(x) for key in ("x0","x1","x2")
                  for x in (int(r[key]), int(r[key])^1)]
            iv = {x^y:power(x^y,order-1) for x in xs for y in xs if x!=y}
            assert len(set(xs))==6
            assert all(power(x,d)^power(x^1,d)==b for x in xs)
            assert all(mul(x,y)==1 for x,y in iv.items())
            rows.append(dict(d=d,b=b,xs=xs,iv=sorted(iv.items())))
assert len(rows)==len({r["d"] for r in rows})==expected[idx]
(out/"packed.json").write_text(json.dumps(dict(beta=beta,modulus=2**n|red,rows=rows),indent=2)+"\n")
header = "import PackedWitness\nnamespace MathFleet.W104.Degree46Final\nopen MathFleet.W23.A401119 MathFleet.W104.PackedWitness\nset_option maxHeartbeats 10000000\nset_option maxRecDepth 150000\n"
sources = [(statement,"OMAStatements/S_oeis_a401119.lean"),
           (w23/"FiberScaling.lean","FleetResearch/W23/A401119/FiberScaling.lean"),
           (gold/"PackedArithmetic.lean","FleetResearch/W23/A401119/PackedArithmetic.lean"),
           (gold/"PackedWitness.lean","PackedWitness.lean")]
for f, target in sources:
    dest = scratch/target
    dest.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(f,dest)
model = "Degree46ModelCheck"
(scratch/(model+".lean")).write_text(header+f"theorem checked_model : packedPow 46 {red} 2 47 (2^46) = 2 := by decide +kernel\n#print axioms checked_model\nend MathFleet.W104.Degree46Final\n")
modules = [x[1][:-5] for x in sources]+[model]
for i,r in enumerate(rows):
    d,b,points,inverses = r["d"],r["b"],r["xs"],r["iv"]
    label = f"{i:03d}"
    name = "Degree46Row"+label
    src = f"import {model}\n"+header.replace("import PackedWitness\n","")
    src += f"def points_{label} : List Nat := {points}\n"
    src += f"def inv_{label} : Nat → Nat\n"+"".join(f"  | {u} => {v}\n" for u,v in inverses)+"  | _ => 0\n"
    src += f"theorem check_{label} : rowCheck 46 {red} 46 {d} {b} points_{label} inv_{label} = true := by decide +kernel\n"
    src += f"theorem excluded_{label} : 6 ≤ OMA.S_oeis_a401119.diffUnif 46 {d} := by\n"
    src += f"  have h := canonical_lower_bound 46 {red} 46 {d} {b} points_{label} inv_{label} (by decide) (by decide) checked_model check_{label}\n"
    src += f"  have hc : points_{label}.toFinset.card = 6 := by decide +kernel\n  exact hc ▸ h\n#print axioms check_{label}\n#print axioms excluded_{label}\nend MathFleet.W104.Degree46Final\n"
    (scratch/(name+".lean")).write_text(src)
    modules.append(name)
version=subprocess.check_output(["lean","--version"],text=True).strip()
def receipt(ok):
    (out/"receipt.json").write_text(json.dumps(dict(accepted=ok,lean=version,commit=os.environ["GITHUB_SHA"],records=records),indent=2)+"\n")
for name in modules:
    source=scratch/(name+".lean")
    obj=source.with_suffix(".olean")
    process=subprocess.run(["lean","-j1","-o",str(obj),str(source)],cwd=scratch,env=lean_env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=process.stdout
    (out/(source.stem+".log")).write_text(log)
    warnings=[line for line in log.splitlines() if "warning:" in line]
    if name=="OMAStatements/S_oeis_a401119":
        warnings=[line for line in warnings if line!=f"{source}:33:8: warning: declaration uses `sorry`"]
    audits=[line for line in log.splitlines() if "depends on axioms:" in line or "does not depend on any axioms" in line]
    good=process.returncode==0 and obj.is_file() and obj.stat().st_size>0 and not warnings and "error:" not in log and "sorryAx" not in log
    for line in audits:
        if "depends on axioms:" in line:
            good=good and set(line.rsplit("[",1)[1].rstrip("]").split(", ")) <= {"propext","Classical.choice","Quot.sound"}
    if name.startswith("Degree46Row"):
        good=good and len(audits)==2 and "excluded_" in audits[1]
    if name=="Degree46ModelCheck":
        good=good and len(audits)==1 and "checked_model" in audits[0]
    records.append(dict(module=name,source_sha256=digest(source),accepted=good,axioms=audits))
    receipt(False)
    print(name,"accepted" if good else "failed",flush=True)
    if not good:
        print(log[-6000:],flush=True)
        raise SystemExit(1)
receipt(True)
