"""Build independent Lean certificates for complete branches of the p=118 case."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent.parent / 'upstream'))
from packed import N, pack, propagate
from adaptive import ROW_MASKS

parser = argparse.ArgumentParser()
parser.add_argument('residual', type=int)
parser.add_argument('--paths', type=Path, required=True)
parser.add_argument('--out', type=Path, required=True)
parser.add_argument('--width', type=int, default=36)
args = parser.parse_args()
case = args.residual
plan = json.loads((here / f'plan-{case}.json').read_text())['plan_by_split_index']
path = json.loads(args.paths.read_text())[str(case)]
pins = [(118,True), (217,True), *((p,False) for p in range(108,118)), *path]
board = (1 << N)-1

def mask(ps, v):
    return sum(1 << p for p in {p for p,c in ps if c == v})

def build(red, blue, i):
    alive, red, blue, _ = propagate(1,red,blue)
    if not alive:
        return (1,)
    unknown = board ^ (red | blue)
    preferred = plan[i] if i < len(plan) else -1
    if preferred >= 0 and (unknown >> preferred) & 1:
        p = preferred
    else:
        best = 16
        for row in ROW_MASKS:
            if row & red: continue
            left = row & unknown
            size = left.bit_count()
            if size < best:
                p = left.bit_length()-1
                best = size
                if best == 2: break
        assert 2 <= best <= 15
    t = build(red | (1 << p), blue, 2*i+1)
    f = build(red, blue | (1 << p), 2*i+2)
    return (t[0]+f[0],p,t,f)

tree = build(mask(pins,True),mask(pins,False),0)
ctor = lambda ps: '['+','.join(f'({p},{str(v).lower()})' for p,v in ps)+']'
out = ['import SplitPins',f'namespace Green14Packed.Sweep.Iteration.Chunked{case}',
       'set_option maxHeartbeats 0','set_option maxRecDepth 100000',
       f'def pins : List (Fin 218 × Bool) := {ctor(pins)}']
chunks=[]
def emit(tree, extra, name):
    w=tree[0]
    if w > args.width:
        _, p, t, f = tree
        l = emit(t,[(p,True)]+extra,name+'t')
        r = emit(f,[(p,False)]+extra,name+'f')
        out.append(f'theorem {name} : SolvedPins ({ctor(extra)} ++ pins) := splitPins {p} {l} {r}')
        return name
    red=[0]*N;blue=[0]*N;cursor=0
    def emit_lane(tr, ps):
        nonlocal cursor
        if len(tr)==1:
            l=cursor;cursor+=1
            for p,v in pins+extra+ps:
                (red if v else blue)[p] |= 1 << l
            return f'.leaf {l}'
        _,p,t,f=tr
        return f'.split {p} ({emit_lane(t,ps+[(p,True)])}) ({emit_lane(f,ps+[(p,False)])})'
    form = emit_lane(tree, [])
    assert cursor == w
    r,b=pack(red,w),pack(blue,w)
    alive,_,_,fuel = propagate(w,r,b)
    assert alive == 0
    chunks.append({'width':w,'sweeps':fuel})
    out.extend([f'private def {name}Tree : CubeCover := {form}',
                f'theorem {name} : SolvedPins ({ctor(extra)} ++ pins) :=',
                f'  solveStripe {w} {fuel} _ {name}Tree {hex(r)} {hex(b)} (by decide +kernel) (by decide +kernel)'])
    return name
emit(tree,[],'case0')
out += ['#print axioms case0',f'end Green14Packed.Sweep.Iteration.Chunked{case}']
text='\n'.join(out)+'\n'
(args.out / f'Chunked{case}.lean').write_text(text)
print(json.dumps({'residual':case,'terminals':tree[0],'pins':len(pins),'chunks':chunks,'bytes':len(text.encode()),'sha256':hashlib.sha256(text.encode()).hexdigest()}),flush=True)
