"""Kernel-check the maximal availability masks for each physical half-population threshold."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import sys

from masked_partition_project import HERE, fold, prepare

population = int(sys.argv[4])
assert population in (21,22)
limit = 40-population
SPACE = "Erdos142Interval90.MaskedTemplate.Pop"+str(population)
build,prior,lean = (Path(a).resolve() for a in sys.argv[1:4])
stock,version,caps,small,emit = prepare(build,prior,lean,"MaskedTemplate",SPACE,
                                        "Erdos142Interval90.MaskedTemplate")
folder = HERE/"matrix/central-compatibility"
manifest = json.loads((folder/"maximal-masked-partitions.json").read_bytes())
raw = (folder/"maximal-masked-partitions.tsv").read_bytes()
assert sha256(raw).hexdigest() == manifest["assignment_sha256"]
records = [tuple(map(int,line.split())) for line in raw.splitlines()]
rows = [(mask,index) for cap,mask,index in records if cap == limit]
templates = manifest["templates"]
assert len(rows) == {18:4118,19:11626}[limit]
assert [mask for mask,_ in rows] == sorted({mask for mask,_ in rows})
for mask,index in rows:
    assert 0 <= mask < 2**22 and 0 <= index < len(templates)
    available = mask | (((1<<23)-1)<<22)
    start = price = 0
    for size in templates[index]:
        assert 0 < size <= 45
        piece = (available >> start) & ((1<<size)-1)
        price += small[piece] if size <= 20 else caps[size]
        start += size
    assert start == 45 and price == limit

base = f"PhysicalMaskedMaximal{population}"
head = [f"def sizes : List Nat := {caps}", "theorem known : CapsValid sizes := ForwardCap45.all",
        "abbrev cap20 := MaskCapacity.Table20.cap",
        "theorem oracle20 : Oracle 20 cap20 := MaskCapacity.Table20.upper",
        "def pieces : Nat → List Nat"]
head += [f"  | {i} => {v}" for i,v in enumerate(templates)]
head += ["  | _ => [45]",
    "def valid (r : Entry) : Bool := decide ((pieces r.2).sum = 45 ∧",
    f"    total cap20 sizes (packed r.1) 0 (pieces r.2) ≤ {limit})",
    f"theorem of_checks {{rows : List Entry}} (ok : rows.all valid = true) : Certified {limit} rows := by",
    "  intro r member","  have test := List.all_eq_true.mp ok r member",
    "  obtain ⟨length, price⟩ := of_decide_eq_true test",
    "  exact Erdos142Interval90.MaskedTemplate.projected (from_tiles oracle20 known (pieces r.2) length price)"]
emit(base, ["MaskedTemplate","ForwardCap45","MaskCapacity20Complete"], head)


def group(i):
    data = rows[96*i:96*(i+1)]
    tag = f"{i:03}"
    name = base+"Group"+tag
    value = "["+", ".join(f"({a},{k})" for a,k in data)+"]"
    emit(name,[base],[f"def rows{tag} : List Entry := {value}",
        f"theorem certified{tag} : Certified {limit} rows{tag} := of_checks (by decide +kernel)"])
    return name, "rows"+tag, "certified"+tag


with ThreadPoolExecutor(max_workers=2) as pool:
    groups = list(pool.map(group,range((len(rows)+95)//96)))


root = base+"Complete"
emit(root,[r[0] for r in groups],[
    "def rows : List Entry := "+fold([r[1] for r in groups],lambda a,b:f"({a} ++ {b})"),
    f"theorem checked : Certified {limit} rows := "+fold([r[2] for r in groups],lambda a,b:f"(Erdos142Interval90.MaskedTemplate.join {a} {b})"),
    f"theorem bound {{s : Nat → Bool}} (free : Free s 90) (density : count s 0 45 ≤ {population})",
    "    (hit : accepts rows (allowed (mask s 0 45)) = true) : count s 0 90 ≤ 40 := by",
    "  have upper := transfer_table checked free hit","  omega"])
exports = stock.audit(build,"AuditPhysicalMaskedMaximal"+str(population),
    [("MaskedTemplate","Erdos142Interval90.MaskedTemplate."+n) for n in ("projected","join","transfer_table")]
    + [(root,SPACE+"."+n) for n in ("checked","bound")])
counts = manifest["physical_union_with_512"][str(population)]["counters"]
receipt = dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
               command=sys.argv,maximal_masks=len(rows),templates=len(templates),modules=2+len(groups),
               population=population,cap=limit,native_physical_words=counts[2]+counts[3],
               table_sha256=manifest["assignment_sha256"],axioms=exports,
               stock_population_completeness=False,exit_status=0)
(build/"masked-partition-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
