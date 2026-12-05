"""Partition the checked finite enumeration by the weight of a prefix."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import json

ROOT = Path(__file__).resolve().parent
CAPS = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18]
def render_list(seq):
    return '[' + ','.join(map(str,seq)) + ']'

@dataclass
class Node:
    i: int
    selected: tuple
    code: int
    need: int
    size: int = 1
    off: object = None
    on: object = None

def generate(n, cap, chunk, batch):
    parts=[]
    joins=[]
    def build(i,prior,code,need):
        root=Node(i,prior,code,need)
        r=n-i
        if r==0 or (CAPS[r] if r<len(CAPS) else r) < need:
            return root
        root.off=build(i+1,prior,code,need)
        root.size+=root.off.size
        if all(not all(((code>>(i-j*d))&1) for j in (1,2,3)) for d in range(1,i//3+1)):
            root.on=build(i+1,(i,)+prior,code+(1<<i),max(need-1,0))
            root.size+=root.on.size
        return root
    tree=build(0,(),0,cap)
    def emit(q):
        r=n-q.i
        prior=render_list(q.selected)
        args=f'{q.i} {prior} {q.code} {q.need}'
        target=f'classify caps maxima{n} {r} {args} = true'
        if q.size<=chunk:
            name=f'part{n}_{len(parts)}'
            parts.append(f'theorem {name} : {target} := by decide +kernel')
            return name
        off=emit(q.off)
        if q.on:
            op=f'step caps maxima{n} {r-1} {args} {off} {emit(q.on)}'
        else:
            op=f'exclude caps maxima{n} {r-1} {args} {off} (by decide)'
        name=f'join{n}_{len(joins)}'
        joins.append(f'private theorem {name} : {target} :=\n  {op}')
        return name
    joined=emit(tree)
    directory=ROOT/f'check{n}'
    directory.mkdir(exist_ok=True)
    def write(name,imports,body):
        content=[*(f'import {m}' for m in imports),'','namespace FourTermInterval.Extrema','',
                'set_option maxHeartbeats 0','set_option maxRecDepth 32768','',*body,'','end FourTermInterval.Extrema','']
        (directory/(name+'.lean')).write_text('\n'.join(content))
    modules=[]
    for i in range(0,len(parts),batch):
        name=f'CheckExtrema{n}Part{i//batch:03}'
        write(name,['ExtremaSplit'],parts[i:i+batch])
        modules.append(name)
    inf=f'''theorem classify{n} {{s : Nat → Bool}} (h : Free s {n}) (size : {cap} ≤ count s 0 {n}) :
    mask s 0 {n} ∈ maxima{n} := by
  have checked := classify_sound h (caps_sound h) {n} 0 [] 0 {cap} (by decide) (by simp) size {joined}
  simpa using checked

#print axioms classify{n}'''
    write(f'Classify{n}',modules,[*joins,inf])
    manifest=dict(width=n,cap=cap,computed_nodes=tree.size,leaf_certificates=len(parts),modules=modules)
    (directory/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(n,cap,tree.size,len(parts),len(modules),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,choices=[26,32])
    p.add_argument('--chunk',type=int,default=800)
    p.add_argument('--batch',type=int,default=5)
    a=p.parse_args()
    generate(a.n, {26:15,32:18}[a.n],a.chunk,a.batch)
