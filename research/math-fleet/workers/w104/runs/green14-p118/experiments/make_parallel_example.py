"""Build a simultaneous two-way branching certificate for every terminal sibling pair."""
from pathlib import Path
import hashlib
import json
import sys

here=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(here/'upstream'))
from packed import N,pack,propagate
data=json.loads((here/'residual-1146-tree.json').read_text())
nodes=data['nodes_postorder'];cherries=[]
def gather(index,route):
    n=nodes[index]
    if 'point' not in n:return
    t,f=n['true'],n['false']
    if 'point' not in nodes[t] and 'point' not in nodes[f]:
        cherries.append((n['point'],data['pins']+route));return
    gather(t,route+[(n['point'],True)])
    gather(f,route+[(n['point'],False)])
gather(data['root'],[])
w=len(cherries);red=[0]*N;blue=[0]*N;selected=[0]*N
for l,(p,pins) in enumerate(cherries):
    selected[p]|=1<<l
    for q,value in pins:(red if value else blue)[q]|=1<<l
r,b,x=pack(red,w),pack(blue,w),pack(selected,w)
live,gr,gb,rounds=propagate(w,r,b)
assert live==(1<<w)-1
yes=propagate(w,gr|x,gb);no=propagate(w,gr,gb|x)
assert yes[0]==no[0]==0
fuel=max(rounds,yes[3],no[3])
src=f'''import ParallelBranch
namespace Green14Packed.Sweep.Iteration.Parallel1146

def w : Nat := {w}
def initial : State := ⟨{hex(r)},{hex(b)},{hex(live)}⟩
def splitMask : Nat := {hex(x)}
def mask : Nat := lowMask (218*w)
set_option maxRecDepth 30000
set_option maxHeartbeats 0

theorem every_parent_alive : advance w (fun _ => mask) {fuel} initial (fun s => s.alive) = {hex(live)} := by decide +kernel
theorem both_closed : parallelReject w (fun _ => mask) (fun _ => splitMask) {fuel} 1 initial = true := by decide +kernel
theorem no_coloring {{l : Nat}} (hl : l<w) {{c : Nat → Bool}} (nr : NoRedTriples c) (nb : NoBlueRuns c) :
    ¬ Realizes w l c initial := parallelReject_sound hl nr nb _ _ _ _ _ both_closed
#print axioms no_coloring
end Green14Packed.Sweep.Iteration.Parallel1146
'''
build=here/'core-cache';(build/'Parallel1146.lean').write_text(src)
print(json.dumps({'terminal_sibling_pairs':w,'distinct_lane_split_points':len({p for p,_ in cherries}),
                  'sweeps':fuel,'closed_children':2*w,'initial_full_lanes':live,'sha256':hashlib.sha256(src.encode()).hexdigest()}))
