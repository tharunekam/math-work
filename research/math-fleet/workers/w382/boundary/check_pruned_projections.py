"""Check projected right-half bounds with independently verified mask-dependent pruning."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from accepted_capacities import restore_capacities
from census22_base import write_source
from forward_tables import render_tables
from native_project import configure

build,prior,exe=(Path(v).resolve() for v in sys.argv[1:4])
stock,compiler,restore=configure(build,prior,exe)
caps=restore_capacities(build,compiler)["capacities"]
for directory,names in [("lean",("TruthColumns","TruthSelections")),("boundary",("BoundarySites","IntervalPartition","ProjectedBound","ProjectedPruning"))]:
    for name in names:
        shutil.copyfile(HERE.parent/directory/(name+".lean"),build/(name+".lean"))
restore("ProjectedPruning")

ns="Erdos142Interval90.Boundary.ProjectedPruning.Data"
def kernel(name,imports,namespace,lines):
    head=["import "+m for m in imports]+["","namespace "+namespace,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
        "open Erdos142Interval90.Boundary Erdos142Interval90.Boundary.ProjectedBound",
        "open Erdos142Interval90.Boundary.ProjectedPruning",
        "set_option maxHeartbeats 0","set_option maxRecDepth 65536",""]
    write_source(build,name,head+lines+["end "+namespace])
    stock.kernel(build,name)

kernel("PrunedCapacity45",["ProjectedPruning","ForwardCap44"],ns,render_tables(45,caps))
rules=[[] for _ in range(45)]
for third in range(45):
    for d in range(1,min(third//2,44-third)+1):
        mask=sum(1 << (third-j*d) for j in range(3))
        rules[third].append((mask,1 << (third+d)))

def advance(past,banned,i):
    for test,bit in rules[i]:
        if past & test == test:
            banned |= bit
    return banned

def geometry(state):
    i,past,banned,need=state
    assert need>0, "a target-size right half survived"
    if i==45 or caps[45-i]<need:return 1,None
    def charge(start,width):
        blocked=((banned >> start) & ((1 << width)-1)).bit_count()
        return min(caps[width],width-blocked)
    for cut in (0,6,11,16):
        k=min(cut,45-i)
        if charge(i,k)+charge(i+k,45-i-k)<need:return 1,None
    off=(i+1,past,banned,need)
    n,tree=geometry(off)
    children=[(off,tree)]
    if not banned & (1 << i):
        chosen=past | (1<<i)
        on=(i+1,chosen,advance(chosen,banned,i),need-1)
        m,tree=geometry(on)
        n+=m
        children.append((on,tree))
    n+=1
    return n,children if n>3000 else None

def check(row):
    a,t=row["early"],row["threshold"]
    stem=f"ProjectedT{t}A{a}"
    space=ns+"."+stem
    start=(0,0,(2**22-1)^a,t)
    nodes,tree=geometry(start)
    assert nodes==row["nodes"]
    leaves,joins=[],[]
    def expression(state):
        i,past,banned,need=state
        return f"AvailabilityCatalogue.classify (score fastCap) (fun _ => false) rows {45-i} {i} {past} {banned} {past} {need} = true"
    def emit(state,tree):
        if tree is None:
            label=f"part{len(leaves):04}"
            leaves.append((label,expression(state)))
            return label
        children=[emit(s,sub) for s,sub in tree]
        i,past,banned,need=state
        args=(f"(score := score fastCap) (accept := fun _ => false) (table := rows) (left := {44-i}) (point := {i}) "
              f"(prior := {past}) (banned := {banned}) (code := {past}) (need := {need-1})")
        if len(children)==1:
            proof=f"AvailabilityCatalogue.classify_blocked {args} (by decide +kernel) {children[0]}"
        else:
            proof=f"AvailabilityCatalogue.classify_split {args} {children[0]} {children[1]}"
        label=f"join{len(joins):04}"
        joins.append((label,expression(state),proof))
        return label
    root=emit(start,tree)
    assert len(leaves)==row["units"] and len(joins)==row["joins"]
    # Eight ground subtrees per source gives the compiler bounded reduction tasks.
    modules=[]
    for i in range(0,len(leaves),8):
        module=stem+f"Part{i//8:03}"
        kernel(module,["PrunedCapacity45"],space,
            [f"theorem {label} : {statement} := by decide +kernel" for label,statement in leaves[i:i+8]])
        modules.append(module)
    lines=[f"private theorem {label} : {statement} := {proof}" for label,statement,proof in joins]
    lines += [f"theorem right_upper : Upper {a} {t-1} := by",
        "  apply ProjectedPruning.projected ForwardCap44.all rows",
        "  rw [← funext fastCap_eq]",
        f"  have bits : excluded {a} = {start[2]} := by decide +kernel",
        "  rw [bits]",f"  exact {root}","",
        "theorem full_upper {s : Nat → Bool} (free : Free s 90)",
        f"    (left : count s 0 45 ≤ {41-t})",
        f"    (origin : allowed (mask s 0 45) &&& {a} = allowed (mask s 0 45)) :",
        "    count s 0 90 ≤ 40 := by",
        "  have total := transfer free right_upper origin","  omega"]
    kernel(stem,modules,space,lines)
    return stem,space,row

spec=json.loads((HERE/"pruned-projections.json").read_bytes())
runmode=sys.argv[4] if len(sys.argv)>4 else "all"
assert runmode in ("all","first") or runmode.isdigit()
rows=[row for p in (21,22) for row in (spec[str(p)] if runmode=="all" else
      spec[str(p)][:1] if runmode=="first" else spec[str(p)][32*int(runmode):32*(int(runmode)+1)])]
assert rows
with ThreadPoolExecutor(max_workers=2) as pool:
    completed=list(pool.map(check,rows))
exports=[(stem,space+"."+name) for stem,space,_ in completed for name in ("right_upper","full_upper")]
exports += [("AvailabilityCatalogue","FourTermInterval.AvailabilityCatalogue."+n) for n in ("complete","thin","root","reject","partition_valid","masked_valid")]
exports += [("ProjectedBound","Erdos142Interval90.Boundary.ProjectedBound."+name)
            for name in ("from_rejection","transfer")]
record={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,
        "mode":runmode,"universal_shapes":len(rows),"native_physical_coverage":sum(x["new_left"] for x in rows),
        "kernel_nodes":sum(x["nodes"] for x in rows),"ground_lemmas":sum(x["units"] for x in rows),
        "axioms":stock.audit(build,"AuditPrunedProjections",exports),"exit_status":0}
(build/"pruned-projection.receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
