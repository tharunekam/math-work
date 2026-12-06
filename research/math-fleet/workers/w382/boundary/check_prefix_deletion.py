"""Compile the local progression-deletion checker and replay the original 45-bit test cases."""
import json
import os
from pathlib import Path
import shutil
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from native_project import configure
from accepted_capacities import restore_capacities

build,prior,exe=(Path(v).resolve() for v in sys.argv[1:4])
stock,version,restore=configure(build,prior,exe)
caps=restore_capacities(build,version)["capacities"]
for area,names in [("lean",["TruthColumns","TruthSelections"]),
    ("boundary",["BoundarySites","IntervalPartition","ExactPrefixCapacity","ExactPrefixDecision"])]:
    for name in names:
        shutil.copyfile(HERE.parent/area/(name+".lean"),build/(name+".lean"))
restore("ExactPrefixDecision")
plan=json.loads((HERE/"prefix-deletion-cases.json").read_bytes())
ns="Erdos142Interval90.Boundary.ExactPrefix"
header=["import ExactPrefixDecision","import ForwardCap45","",f"namespace {ns}.Original",
    "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped",
    f"open {ns}","set_option maxHeartbeats 0","set_option maxRecDepth 65536","",
    f"def capacities : List Nat := {caps}","theorem known : CapsValid capacities := ForwardCap45.all"]
declarations=[]
for i,row in enumerate(plan):
    w,cut,pop=row["left"],row["cut"],row["population"]
    assert 0<=w<2**45 and w.bit_count()==pop
    assert all(not (w&(w>>d)&(w>>(2*d))&(w>>(3*d))) for d in range(1,15))
    early=((row["available"]|(((1<<23)-1)<<22))&((1<<cut)-1))
    assert early==row["early_mask"] and early.bit_count()==row["early_count"]
    assert 40-pop-caps[45-cut]==row["budget"] and row["good"]
    header.extend([f"theorem original{i:02} {{s : Nat → Bool}} (free : Free s 90)",
        f"    (physical : mask s 0 45 = {w}) : count s 0 90 ≤ 40 := by",
        f"  have density : count s 0 45 = {pop} := count_from_mask physical (by decide +kernel)",
        f"  have passes : acceptsCut (bound capacities) {40-pop} {cut} (mask s 0 45) = true := by",
        "    rw [physical]","    decide +kernel",
        "  have complete := cut_upper known free passes","  omega"])
    declarations.append(("OriginalPrefixDeletion",f"{ns}.Original.original{i:02}"))
header.append(f"end {ns}.Original")
(build/"OriginalPrefixDeletion.lean").write_text("\n".join(header)+"\n",encoding="utf-8",newline="\n")
stock.kernel(build,"OriginalPrefixDeletion")
declarations+=[("GroupedMask","FourTermInterval.GroupedMask."+n) for n in [
    "from_checked","block_of_local","block_upper","by_population","by_progression","partition_upper"]]
declarations+=[("ExactPrefixCapacity",ns+".upper")]+[("ExactPrefixDecision",ns+"."+n) for n in [
    "verify_sound","cut_upper","any_cut_upper","count_from_mask"]]
audit=stock.audit(build,"AuditPrefixDeletion",declarations)
report={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
    "fixed_left_masks":len(plan),"original_cut_lengths":sorted({x["cut"] for x in plan}),
    "axioms":audit,"exit_status":0}
(build/"prefix-deletion.receipt.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report),flush=True)
