"""Check classification of every dense tail and four complete 90-site implications."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from accepted_capacities import restore_capacities
from census22_base import write_source
from forward_tables import render_tables
from native_project import configure
from ranged_catalogue import check_prefix

build,prior,exe=(Path(v).resolve() for v in sys.argv[1:4])
stock,compiler,restore=configure(build,prior,exe)
caps=restore_capacities(build,compiler)["capacities"]
for directory,names in [
        ("lean",("TruthColumns","TruthSelections")),
        ("substitution",("QuarterCatalogue",)),
        ("boundary",("BoundarySites","IntervalPartition","ExactPrefixCapacity","ExactPrefixDecision",
                     "ExtremalTail","MixedTail","MixedLayers","MixedForest"))]:
    for name in names:
        shutil.copyfile(HERE.parent/directory/(name+".lean"),build/(name+".lean"))
restore("MixedForest")
restore("RangedCatalogue")

ns="FourTermInterval.DenseTailData"
options=["set_option maxRecDepth 65536","set_option maxHeartbeats 0"]
def kernel(name,imports,namespace,lines):
    header=["import "+m for m in imports]+["","namespace "+namespace,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open Erdos142Interval90.Boundary Erdos142Interval90.Boundary.MixedTail",
        "open Erdos142Interval90.Boundary.MixedForest",*options,""]
    write_source(build,name,header+lines+["","end "+namespace])
    stock.kernel(build,name)

kernel("DenseTailData",["RangedCatalogue","MixedForest","ForwardCap22","ForwardCap45"],
       ns,render_tables(23,caps))
inputs=json.loads((HERE/"mixed-layers.json").read_bytes())
cases=inputs["cases"]
packet_dir=build.parent/(build.name+"-tail-inputs")
subprocess.run(["node",str(HERE/"emit_mixed_layers.mjs"),str(packet_dir)],check=True)

def nested(items,join):
    if len(items)==1:return items[0]
    mid=len(items)//2
    return join(nested(items[:mid],join),nested(items[mid:],join))

def add(x,y):
    return f"({x} ++ {y})"

def append(x,y):
    return f"(MixedForest.append {x} {y})"

def load_packet(w,n,key):
    relative=f"case-{w}/density-{n}/prefix-{key:02}.jsonl"
    path=packet_dir/relative
    if relative not in inputs["sha256"]:
        assert not path.is_file()
        return []
    data=path.read_bytes()
    assert hashlib.sha256(data).hexdigest()==inputs["sha256"][relative]
    result=[json.loads(line) for line in data.splitlines()]
    assert all(tail%32==key and tail.bit_count()==n for tail,_ in result)
    assert [t for t,_ in result]==sorted({t for t,_ in result})
    return result

def prefix(n,key):
    relevant=[case for case in cases if case["min"]<=n]
    packets=[load_packet(case["w"],n,key) for case in relevant]
    words=[t for t,_ in packets[0]]
    assert all([t for t,_ in rows]==words for rows in packets)
    base=f"DenseN{n}K{key:02}"
    namespace=ns+"."+base
    # A complete physical progression among the first five sites handles
    # the excluded prefix without searching any continuations.
    obstruction=next(((a,d) for d in range(1,2) for a in range(5-3*d)
                      if all(key & (1 << (a+i*d)) for i in range(4))),None)
    if obstruction:
        assert not words
        a,d=obstruction
        kernel(base,["DenseTailData"],namespace,["def words : List Nat := []",
            f"theorem cover : RangedCatalogue.Cover 23 5 {n} {key} {key+1} words :=",
            f"  RangedCatalogue.obstructed (a := {a}) (d := {d}) (by decide) (by decide) "
            "(by decide) (by decide +kernel)"])
        geometry={"nodes":0,"ground":0,"size":0}
    else:
        geometry=check_prefix(23,5,key,n,words,caps,3000,"DenseTailData",namespace,base+"Origin",kernel)
        kernel(base,[base+"Origin"],namespace,[
            f"theorem cover : RangedCatalogue.Cover 23 5 {n} {key} {key+1} words := RangedCatalogue.single covered"])
    block_module=base+"Trees"
    lines=[]
    for case,packet in zip(relevant,packets,strict=True):
        w,a,p=case["w"],case["a"],case["p"]
        b=41-p-n-1
        groups=[]
        for start in range(0,len(packet),24):
            label=f"g{w}x{start//24:03}"
            literals=[]
            for t,nodes in packet[start:start+24]:
                nodes_text=",".join(f"({m},{reason})" for m,reason in nodes)
                literals.append(f"({t},[{nodes_text}])")
            lines += [f"private def {label} : List MixedForest.Entry := ["+",\n".join(literals)+"]",
                f"private theorem {label}ok : Certified {a} {b} ({label}.map Prod.fst) :=",
                f"  MixedForest.block {label} (by decide +kernel)"]
            groups.append(label)
        if groups:
            listed=nested([f"({g}.map Prod.fst)" for g in groups],add)
            proof=nested([g+"ok" for g in groups],append)
            lines += [f"theorem trees{w} : Certified {a} {b} words := by",
                f"  have same : {listed} = words := by decide +kernel",
                "  rw [← same]",f"  exact {proof}"]
        else:
            lines += [f"theorem trees{w} : Certified {a} {b} words := by",
                "  have empty : words = [] := by decide +kernel",
                "  rw [empty]","  intro t member","  exact False.elim (List.not_mem_nil member)"]
    kernel(block_module,[base],namespace,lines)
    return geometry

def density(n):
    with ThreadPoolExecutor(max_workers=2) as pool:
        records=list(pool.map(lambda key:prefix(n,key),range(32)))
    stems=[f"DenseN{n}K{key:02}" for key in range(32)]
    module=f"DenseTail{n}"
    size=sum(r["size"] for r in records)
    assert size=={14:12,13:1186,12:15584}[n]
    lines=["def targets : List Nat := "+nested([s+".words" for s in stems],add),
        f"theorem all_ranges : RangedCatalogue.Cover 23 5 {n} 0 32 targets :=",
        "  "+nested([s+".cover" for s in stems],lambda x,y:f"(RangedCatalogue.append {x} {y})"),
        f"theorem classified (v : Nat → Bool) (free : Free v 23) (size : count v 0 23 = {n}) :",
        "    mask v 0 23 ∈ targets := RangedCatalogue.complete all_ranges v free size"]
    for row in cases:
        if row["min"]>n:continue
        w,a,b=row["w"],row["a"],41-row["p"]-n-1
        lines.extend([f"theorem layer{w} : Layer {n} {a} {b} :=",
            "  MixedForest.layer classified "+nested([s+".trees"+str(w) for s in stems],append)])
    kernel(module,[s+"Trees" for s in stems],ns+"."+module,lines)
    exports=[(module,ns+"."+module+".classified")]+[(module,ns+"."+module+".layer"+str(c["w"]))
        for c in cases if c["min"]<=n]
    audit=stock.audit(build,"Audit"+module,exports)
    record={"density":n,"tails":size,"geometry":records,"axioms":audit,"exit_status":0}
    (build/(module+".receipt.json")).write_text(json.dumps(record,indent=2)+"\n")
    print(json.dumps({"density":n,"tails":size,"verified":True}),flush=True)
    return module

modules=[density(n) for n in (14,13,12)]
lines=[]
exports=[]
for case in cases:
    p,w,a,lower=case["p"],case["w"],case["a"],case["min"]
    target=41-p
    lines.extend([f"theorem upper{w} {{s : Nat → Bool}} (free : Free s 90)",
        f"    (origin : mask s 0 45 = {w}) : count s 0 90 ≤ 40 := by",
        f"  have size : count s 0 45 = {p} := ExactPrefix.count_from_mask origin (by decide +kernel)",
        f"  have actual : Erdos142Interval90.Boundary.allowed (mask s 0 45) = {a} := by rw [origin]; decide +kernel",
        f"  have front : GroupedMask.Local 22 (Erdos142Interval90.Boundary.allowed (mask s 0 45)) {target-lower} := by",
        "    rw [actual]", "    exact ExactPrefix.verify_sound (by decide +kernel : "
        f"ExactPrefix.verify 22 22 {a} {target-lower} = true)",
        f"  have layers (n : Nat) (lo : {lower} ≤ n) (hi : n ≤ 14) :",
        f"      Layer n (Erdos142Interval90.Boundary.allowed (mask s 0 45)) ({target}-n-1) := by",
        "    rw [actual]",
        "    have cases : "+" ∨ ".join(f"n = {n}" for n in range(lower,15))+" := by omega",
        "    rcases cases with "+" | ".join("rfl" for _ in range(lower,15))])
    lines.extend(f"    · exact DenseTail{n}.layer{w}" for n in range(lower,15))
    lines.extend([f"  have sharp := layered_bound (threshold := {target}) (lower := {lower}) "
        f"(frontMax := {target-lower}) ForwardCap45.all (by decide +kernel) free (by decide) (by decide) front layers",
        "  rw [size] at sharp", "  omega",""])
    exports.append(("DenseTailPhysical",ns+".Physical.upper"+str(w)))
kernel("DenseTailPhysical",modules,ns+".Physical",lines)
receipt={"worker":os.environ["GITHUB_SHA"],"compiler":compiler,"run":os.environ["GITHUB_RUN_ID"],
    "physical_cases":cases,"ordinary_capacities":47599167474,
    "axioms":stock.audit(build,"AuditDenseTailPhysical",exports),"exit_status":0}
(build/"dense-tail-physical.receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
