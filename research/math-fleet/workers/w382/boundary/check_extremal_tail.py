"""Check the extremal-tail implication and its exact 90-site applications."""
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
    ("substitution",["QuarterCatalogue"]),
    ("boundary",["BoundarySites","IntervalPartition","ExactPrefixCapacity","ExactPrefixDecision","ExtremalTail"])]:
    for name in names:
        shutil.copyfile(HERE.parent/area/(name+".lean"),build/(name+".lean"))
restore("ExtremalTail")
spec=json.loads((HERE/"suffix14.json").read_bytes())
examples={kind:[] for kind in [21,22]}
for left in [21,22]:
    seen=set()
    for e in spec["cases"][str(left)]["examples"]:
        if e["late_blocked_by_triples"] and e["available"] not in seen:
            seen.add(e["available"]);examples[left].append(e["word"])
ns="Erdos142Interval90.Boundary"
lines=["import ExtremalTail","import ForwardCap45","",f"namespace {ns}.End14Examples",
    "open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema",
    "set_option maxHeartbeats 0","set_option maxRecDepth 65536","",
    f"def capacities : List Nat := {caps}","theorem known : CapsValid capacities := ForwardCap45.all",
    "theorem height : bound capacities 23 ≤ 14 := by decide +kernel",
    f"theorem same : Erdos142Interval90.QuarterCatalogue.targets = {spec['tail14']} := by decide +kernel"]
names=[]
for left in [21,22]:
    for i,w in enumerate(examples[left]):
        name=f"upper{left}_{i}";k=27-left
        assert w.bit_count()==left and k+13+left==40
        lines.extend([f"theorem {name} {{s : Nat → Bool}} (free : Free s 90) (origin : mask s 0 45 = {w}) :",
            "    count s 0 90 ≤ 40 := by",
            f"  have density : count s 0 45 = {left} := ExactPrefix.count_from_mask origin (by decide +kernel)",
            f"  have ok : ExtremalTail.checks {k} (mask s 0 45) = true := by rw [origin]; decide +kernel",
            "  have endBound := ExtremalTail.checked known height free (by decide) ok","  omega"])
        names.append(("End14Examples",ns+".End14Examples."+name))
lines.append("end "+ns+".End14Examples")
(build/"End14Examples.lean").write_text("\n".join(lines)+"\n",encoding="utf-8",newline="\n")
stock.kernel(build,"End14Examples")
names.extend([("ExtremalTail",ns+".ExtremalTail."+n) for n in ["clear","exclusion","checked"]])
names.append(("QuarterCatalogue","Erdos142Interval90.QuarterCatalogue.classified"))
audit=stock.audit(build,"AuditEnd14",names)
record={"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
    "extremal_tails":12,"exact_left_words":examples,"axioms":audit,"exit_status":0}
(build/"end14.receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record),flush=True)
