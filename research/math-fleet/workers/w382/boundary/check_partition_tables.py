"""Prove the physical right-half bounds from short partitions of [0,45)."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from accepted_capacities import restore_capacities
from native_project import configure

build,prior,exe=(Path(p).resolve() for p in sys.argv[1:4])
mode=sys.argv[4]
population=int(sys.argv[5]) if len(sys.argv)>5 else 22
assert mode in ("pilot","all") and population in (21,22)
right=40-population
stock,version,restore=configure(build,prior,exe)
caps=restore_capacities(build,version)["capacities"]
for name in ("TruthColumns","TruthSelections"):
    shutil.copyfile(HERE.parent/"lean"/(name+".lean"),build/(name+".lean"))
for name in ("BoundarySites","IntervalPartition"):
    shutil.copyfile(HERE/(name+".lean"),build/(name+".lean"))
restore("IntervalPartition")
spec=json.loads((HERE/f"partition{population}.json").read_bytes())
if population==22:
    templates=spec["partitions"]
    raw=build/"partition-assignments.tsv"
    subprocess.run(["node",str(HERE/"partition_budget.mjs"),str(raw)],check=True)
    triples=[tuple(map(int,line.split())) for line in raw.read_text().splitlines()]
    assert len(triples)==spec["covered"]==63500
    allowed={}
    for word,availability,index in triples:
        assert availability not in allowed or allowed[availability]==index
        allowed[availability]=index
    assert len(allowed)==spec["distinct_early_availability"]==8146
    identity=spec["assignment_sha256"]
else:
    output=build/"availability21.json"
    subprocess.run(["node",str(HERE/"partition21.mjs"),str(output)],check=True)
    data=json.loads(output.read_bytes())
    allowed=dict(data["pairs"])
    templates=data["partitions"]
    assert len(allowed)==len(data["pairs"])==spec["distinct_available"]==50330
    assert len(templates)==57 and data["covered"]==spec["covered"]==1664282
    identity=spec["word_digest"]
ns=f"Erdos142Interval90.Boundary.Partition{population}"
def kernel(name,imports,lines):
    header=["import "+n for n in imports]+["","namespace "+ns,"open Erdos142Interval90.Boundary",
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["end "+ns])+"\n",encoding="utf-8",newline="\n")
    stock.kernel(build,name)

lines=[f"def capacities : List Nat := {caps}","theorem known : CapsValid capacities := ForwardCap45.all",
    "def sites (a i : Nat) : Bool := if i < 22 then a.testBit i else true",
    "def parts : Nat → List Nat"]
lines += [f"  | {i} => {parts}" for i,parts in enumerate(templates)]
lines += ["  | _ => [45]",
    "def fits (entry : Nat × Nat) : Bool := decide ((parts entry.2).sum = 45 ∧",
    f"    budget (bound capacities) (sites entry.1) 0 (parts entry.2) ≤ {right})",
    "theorem suffix_of_entry {s : Nat → Bool} (free : Free s 90) {a i : Nat}",
    f"    (origin : allowed (mask s 0 45) = a) (checked : fits (a,i) = true) : count s 45 45 ≤ {right} := by",
    "  obtain ⟨length, price⟩ := of_decide_eq_true checked",
    f"  change budget (bound capacities) (sites a) 0 (parts i) ≤ {right} at price",
    "  have cert := partition_total known free (parts i) length",
    "  have same : possible (mask s 0 45) = sites a := by",
    "    funext j","    simp only [possible,sites,origin]",
    "  rw [same] at cert",
    "  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45",
    "  omega",
    "def IsCovered (rows : List (Nat × Nat)) : Prop := ∀ {s : Nat → Bool}, Free s 90 →",
    f"  ∀ p ∈ rows, allowed (mask s 0 45) = p.1 → count s 45 45 ≤ {right}",
    "theorem of_checks {rows : List (Nat × Nat)} (good : rows.all fits = true) : IsCovered rows := by",
    "  intro s free p member origin", "  exact suffix_of_entry free origin (List.all_eq_true.mp good _ member)",
    "theorem append_covered {xs ys : List (Nat × Nat)} (x : IsCovered xs) (y : IsCovered ys) : IsCovered (xs++ys) := by",
    "  intro s free p member origin", "  rcases List.mem_append.mp member with l | r",
    "  · exact x free p l origin", "  · exact y free p r origin"]
kernel(f"Partition{population}Core",["IntervalPartition","ForwardCap45"],lines)
ordered=sorted(allowed.items())
if mode=="pilot":
    # Every distinct template, including its longest four-part partitions.
    ordered=[next(item for item in ordered if item[1]==index) for index in range(len(templates))]
def balanced(values,func):
    if len(values)==1:return values[0]
    mid=len(values)//2
    return func(balanced(values[:mid],func),balanced(values[mid:],func))
def compile_group(j):
    name=f"Partition{population}Group{j:03}"
    rows=ordered[128*j:128*(j+1)]
    literal="["+ ", ".join(f"({a},{i})" for a,i in rows)+"]"
    kernel(name,[f"Partition{population}Core"],[f"def rows{j:03} : List (Nat × Nat) := {literal}",
        f"theorem certified{j:03} : IsCovered rows{j:03} := of_checks (by decide +kernel)"])
    return name
with ThreadPoolExecutor(max_workers=2) as pool:
    groups=list(pool.map(compile_group,range((len(ordered)+127)//128)))
root=f"Partition{population}Complete"
labels=[f"rows{j:03}" for j in range(len(groups))]
proofs=[f"certified{j:03}" for j in range(len(groups))]
kernel(root,groups,["def rows : List (Nat × Nat) := "+balanced(labels,lambda l,r:f"({l}++{r})"),
    "theorem covered : IsCovered rows := "+balanced(proofs,lambda l,r:f"(append_covered {l} {r})"),
    f"theorem upper40 {{s : Nat → Bool}} (free : Free s 90) (density : count s 0 45 ≤ {population})",
    "    {a i : Nat} (listed : (a,i) ∈ rows) (origin : allowed (mask s 0 45) = a) : count s 0 90 ≤ 40 := by",
    "  have suffix := covered free (a,i) listed origin",
    "  have split : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45","  omega"])
exports=stock.audit(build,f"AuditPartition{population}",[("IntervalPartition","Erdos142Interval90.Boundary."+n)
    for n in ("possible_at","partition_upper","partition_total")]+[(root,ns+"."+n) for n in ("covered","upper40")])
rec={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,"mode":mode,
    "ordinary_capacities":47599167474,"physical_availability_patterns":len(ordered),"partitions":len(templates),
    "enumerated_left_masks":spec["covered"],"enumeration_sha256":identity,
    "scope":f"Every free selection with a certified availability pattern and at most {population} points in its first half has total at most 40.",
    "axioms":exports,"exit_status":0}
(build/f"partition{population}.receipt.json").write_text(json.dumps(rec,indent=2)+"\n")
print(json.dumps(rec),flush=True)
