"""Keep the smallest reachable learned-clause dependency sets after RUP re-proving."""
from pathlib import Path
from collections import defaultdict
import argparse,gzip,sys
from hashlib import sha256
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT))
from emit_signotope import read_proof

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('cnf','lrat','work'):p.add_argument(name,type=Path)
    p.add_argument('--select',action='store_true');args=p.parse_args()
    vs,db,r,base=read_proof(args.cnf,args.lrat)
    args.work.mkdir(exist_ok=True)
    signed=[[(-1 if v%2==0 else 1)*vs[v//2] for v in c] for c in db]
    if not args.select:
        with (args.work/'input').open('w') as f:
            print(max(vs),len(db),base,file=f)
            for c in signed:print(*c,0,file=f)
        return
    opts=[[] for c in db]
    with (args.work/'alternatives').open() as f:
        for line in f:
            i,*h=map(int,line.split())
            # Preserve the full independently verified clause, including its order.
            falsified=set(db[i])
            for j in h:
                assert j<i
                free=[v for v in db[j] if v not in falsified]
                if not free:break
                assert len(free)==1,(i,j,free)
                falsified.add(free[0]^1)
            else:raise ValueError(f'no conflict at {i}')
            opts[i].append(h)
    dependencies=[0]*len(db);chosen=[[] for _ in db]
    for i in range(base,len(db)):
        options=opts[i]+[r[i-base]]
        def closure(h):
            seen=0
            for j in h:
                if j>=base:seen|=dependencies[j]|(1<<(j-base))
            return seen
        _,_,needed,h=min((s.bit_count(),len(h),s,h) for h in options for s in [closure(h)])
        chosen[i]=h;dependencies[i]=needed
    keep=set();todo=[len(db)-1]
    while todo:
        i=todo.pop()
        if i not in keep:
            keep.add(i);todo.extend(chosen[i])
    original=[list(map(int,l.split()))[:-1] for l in args.cnf.read_text().splitlines() if l and l[0] not in 'pc']
    lookup={tuple(c):i for i,c in enumerate(original,1)}
    ids={i:lookup[tuple(signed[i])] for i in keep if i<base}
    n=len(original)
    with (args.work/'best.lrat').open('w') as f:
        for i in sorted(k for k in keep if k>=base):
            n+=1;ids[i]=n
            print(n,*signed[i],0,*(ids[j] for j in chosen[i]),0,file=f)
    data=(args.work/'best.lrat').read_bytes()
    (args.work/'best.lrat.gz').write_bytes(gzip.compress(data,mtime=0))
    print('inputs',sum(i<base for i in keep),'learned',sum(i>=base for i in keep),'hints',sum(len(chosen[i]) for i in keep),'sha256',sha256(data).hexdigest())
if __name__=='__main__':main()
