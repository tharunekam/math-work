"""Build a shallow cover, then solve every surviving lane without further point hints."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
from collections import Counter

here=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(here/'upstream'))
from packed import N,pack,propagate
from vector_select import candidates

def create(case,cut_depth,output):
    if case!=1146:raise ValueError('Only the archived 1146 reference tree is installed')
    j=json.loads((here/'residual-1146-tree.json').read_bytes());ns=j['nodes_postorder'];pins=j['pins'];branches=[]
    def cut(i,left,route):
        node=ns[i]
        if not left or 'point' not in node:
            lane=len(branches);branches.append(pins+route);return f'.leaf {lane}'
        p=node['point']
        return f".split {p} ({cut(node['true'],left-1,route+[(p,True)])}) ({cut(node['false'],left-1,route+[(p,False)])})"
    form=cut(j['root'],cut_depth,[])
    w=len(branches)
    def plane(v):
        rows=[0]*N
        for l,assign in enumerate(branches):
            for p,value in assign:
                if value==v:rows[p]|=1<<l
        return pack(rows,w)
    r,b=plane(True),plane(False)
    stats={'nodes':0,'branch_nodes':0,'max_depth':0,'max_sweeps':0,'lane_splits':0}
    def follow(red,blue,active,depth):
        stats['nodes']+=1;stats['max_depth']=max(stats['max_depth'],depth)
        living,red,blue,rounds=propagate(w,red,blue,alive=active)
        stats['max_sweeps']=max(stats['max_sweeps'],rounds)
        if not living:return
        if depth>=32:raise ValueError('excess split depth')
        stats['branch_nodes']+=1;stats['lane_splits']+=living.bit_count()
        chosen=candidates(w,red,blue)
        follow(red|chosen,blue,living,depth+1)
        follow(red,blue|chosen,living,depth+1)
    follow(r,b,(1<<w)-1,0)
    fuel=stats['max_sweeps'];depth=stats['max_depth'];name=f'VectorResidual{case}Cut{cut_depth}'
    ps=','.join(f'({p},{str(v).lower()})' for p,v in pins)
    text=f'''import VectorCover
namespace Green14Packed.Sweep.Iteration.{name}
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def pins : List (Fin 218 × Bool) := [{ps}]
def tree : CubeCover := {form}
def reds : Nat := {hex(r)}
def blues : Nat := {hex(b)}
theorem geometric_coverage :
    fastCover {w} reds blues tree (pinWidth {w} pins ⟨0,0,lowMask (1*{w})⟩) = true := by decide +kernel
theorem geometry_closes :
    vectorCheck {w} {fuel} {depth} reds blues = true := by decide +kernel
theorem case_closed : SolvedPins pins :=
  solveVectorCover {w} {fuel} {depth} pins tree reds blues geometric_coverage geometry_closes
#print axioms case_closed
end Green14Packed.Sweep.Iteration.{name}
'''
    (output/(name+'.lean')).write_text(text)
    return {**stats,'residual':case,'cut_depth':cut_depth,'initial_cover_leaves':w,'initial_split_hints':w-1,
            'hints_below_initial_cover':0,'source_sha256':hashlib.sha256(text.encode()).hexdigest(),'source_bytes':len(text.encode())}
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('cut',type=int);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args()
    print(json.dumps(create(1146,a.cut,a.out),indent=2))
