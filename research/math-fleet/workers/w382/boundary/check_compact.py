"""Kernel-check all symbolic boundary tests and their unrestricted original-board implications."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"census"))
from native_project import configure
from accepted_capacities import restore_capacities

build,prior,exe=map(lambda s:Path(s).resolve(),sys.argv[1:4])
stock,version,restore=configure(build,prior,exe)
caps=restore_capacities(build,version)["capacities"]
for folder,names in [("lean",["TruthSelections","TruthColumns"]),
    ("boundary",["BoundarySites","IntervalPartition","CompactBoundary"])]:
    for name in names:
        shutil.copyfile(HERE.parent/folder/(name+".lean"),build/(name+".lean"))
restore("CompactBoundary")
subprocess.run(["node",str(HERE/"compact_criteria.mjs")],check=True)
reference=json.loads((HERE/"compact-criteria.json").read_bytes())
ns="Erdos142Interval90.Boundary.Compact"
code=["import CompactBoundary","import ForwardCap45","",f"namespace {ns}",
      "open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema",
      "set_option maxHeartbeats 0","set_option maxRecDepth 65536","",
      f"def capacities : List Nat := {caps}","theorem known : CapsValid capacities := ForwardCap45.all"]
for limit in [18,19]:
    records=reference[str(limit)]["tests"]
    refs=[f"⟨{t['cut']},{t['start']},{t['width']},{t['budget']}⟩" for t in records]
    code.extend([f"def tests{limit} : List Test := ["+", ".join(refs)+"]",
        f"theorem approved{limit} : tests{limit}.all (good (bound capacities) {limit}) = true := by decide +kernel",
        f"def qualifies{limit} (word : Nat) := tests{limit}.any (fun r => passes r word)",
        f"theorem upper{limit} {{s : Nat → Bool}} (free : Free s 90) (density : count s 0 45 ≤ {40-limit})",
        f"    (hit : qualifies{limit} (mask s 0 45) = true) : count s 0 90 ≤ 40 := by",
        f"  have bound := family_upper known free tests{limit} approved{limit} hit","  omega"])
code.append("end "+ns)
(build/"ShortBoundaryTests.lean").write_text("\n".join(code)+"\n",encoding="utf-8",newline="\n")
stock.kernel(build,"ShortBoundaryTests")
proofs=[("CompactBoundary",ns+"."+n) for n in ("test_upper","family_upper")]
proofs+=[("ShortBoundaryTests",ns+"."+n) for n in ("approved18","approved19","upper18","upper19")]
audit=stock.audit(build,"AuditShortBoundary",proofs)
report={"head":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
  "scope":"Two original 90-site implications; 45 symbolic tests with first-half count at most 21 and 33 with count at most 22.",
  "exhaustive_numeric_masks":4194304,"capacities_run":47599167474,"axioms":audit,"exit_status":0}
(build/"short-boundary.receipt.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report),flush=True)
