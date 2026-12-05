"""Replay the first simultaneous failed-literal conclusions on the red-86 branch of case 1146."""
import hashlib
import json
from pathlib import Path
import sys

packet = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(packet / "upstream"))
from packed import N, pack, propagate

def render(pins):
    return "[" + ",".join(f"({p},{str(v).lower()})" for p,v in pins)+"]"

case = json.loads((packet / "residual-1146-tree.json").read_bytes())
base = [(86,True), *case["pins"]]
forced = [(p,False) for p in [47,53,71,80,83,89,95,104,158,161]]
w = len(forced)
bits = (1<<w)-1
reds,blues = [0]*N,[0]*N
for p,v in base:
    (reds if v else blues)[p] = bits
for lane,(p,wanted) in enumerate(forced):
    (blues if wanted else reds)[p] |= 1<<lane
red,blue = pack(reds,w),pack(blues,w)
remaining,_,_,fuel=propagate(w,red,blue)
if remaining:
    raise ValueError("a contrary choice survived simple propagation")
source=f"""import FailedLiterals
namespace Green14Packed.Sweep.Iteration.Probe1146
set_option maxHeartbeats 0
set_option maxRecDepth 40000
def input : List (Fin 218 × Bool) := {render(base)}
def forced : List (Fin 218 × Bool) := {render(forced)}
def reds : Nat := {hex(red)}
def blues : Nat := {hex(blue)}

theorem ten_forced_colors (c : Nat → Bool) (nr : NoRedTriples c) (nb : NoBlueRuns c)
    (starting : agrees c input) : agrees c forced := by
  have valid := pinWidth_sound {w} input _ starting (uniform_seed {w} c)
  apply probeFits_sound nr nb valid {fuel} (red := reds) (blue := blues) (i := 0)
  · decide +kernel
  · decide +kernel

#print axioms ten_forced_colors
end Green14Packed.Sweep.Iteration.Probe1146
"""
out=Path(sys.argv[1]);out.mkdir(exist_ok=True)
(out/"Probe1146.lean").write_text(source)
receipt={"original_residual":1146,"additional_red_pin":86,"forced_blue":[p for p,_ in forced],
         "seed_literals":len(base),"negative_probe_lanes":w,"simultaneous_sweeps":fuel,
         "survivors":remaining,"source_sha256":hashlib.sha256(source.encode()).hexdigest()}
(out/"Probe1146.geometry.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(receipt,flush=True)
