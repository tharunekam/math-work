"""Generate independently checkable proofs from an untrusted finite 4-AP certificate."""
import argparse
import json
import sys
from pathlib import Path

def emit(generator,n,b,path,chunk_size,group_size):
    tree,stats=generator.solve(n,b+1)
    sizes={}
    def measure(t):
        sizes[id(t)]=1 if t[0]!='split' else 1+measure(t[2])+measure(t[3])
        return sizes[id(t)]
    measure(tree)
    leaves=[]
    joins=[]
    namespace=f'FourTermInterval.Sharded{n}'
    header=f'namespace {namespace}\nopen Packing Partition\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n'
    def subtree(t,yes,no):
        if sizes[id(t)]<=chunk_size:
            i=len(leaves)
            leaves.append((t,yes,no))
            return f'leaf{i}'
        _,i,on,off=t
        a=subtree(on,[i]+yes,no)
        c=subtree(off,yes,[i]+no)
        name=f'join{len(joins)}'
        joins.append(f'private theorem {name} : Bounded {n} {b} {yes} {no} :=\n  combine (by decide : {i} < {n}) {a} {c}')
        return name
    root=subtree(tree,[],[])
    path.mkdir(parents=True,exist_ok=True)
    modules=[]
    for start in range(0,len(leaves),group_size):
        name=f'Part{n}x{start//group_size:04}'
        parts=['import Partition',header]
        for i in range(start,min(start+group_size,len(leaves))):
            t,yes,no=leaves[i]
            parts.append(f'private def t{i} : Certificate :=\n  '+generator.render(t))
            parts.append(f'theorem leaf{i} : Bounded {n} {b} {yes} {no} :=\n  checked t{i} (by decide +kernel)')
        parts.append(f'end {namespace}')
        (path/f'{name}.lean').write_text('\n\n'.join(parts)+'\n')
        modules.append(name)
    pieces=[*(f'import {m}' for m in modules),header,*joins,f'theorem bound {{s : Nat → Bool}} (h : Free s {n}) : count s 0 {n} ≤ {b} :=\n  Partition.upper {root} h','#print axioms bound',f'end {namespace}']
    (path/f'Bound{n}.lean').write_text('\n\n'.join(pieces)+'\n')
    meta={'n':n,'upper':b,'statistics':dict(stats),'kernel_chunks':len(leaves),'modules':modules,'join_module':f'Bound{n}'}
    (path/'manifest.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(n,b,len(leaves),len(modules),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('length',type=int);p.add_argument('upper',type=int);p.add_argument('output',type=Path)
    p.add_argument('--generator-dir',type=Path,required=True)
    p.add_argument('--chunk',type=int,default=320);p.add_argument('--group',type=int,default=6)
    a=p.parse_args()
    if min(a.chunk,a.group,a.length)<=0: p.error('length and partition sizes must be positive')
    sys.path.insert(0,str(a.generator_dir.resolve()))
    import generate
    emit(generate,a.length,a.upper,a.output,a.chunk,a.group)
