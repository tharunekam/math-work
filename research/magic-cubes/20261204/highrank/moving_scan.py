"""Variable-pivot scan with exact p-adic unit signatures and final exact tests."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

import numpy as np
import sympy as sp
from seed_3367_moving import points
from column_verify import root


def residues(path,values,nprimes):
    accepted=[]
    with path.open('wb') as f:
        f.write(struct.pack('<ii',len(values),nprimes))
        for p0 in sp.primerange(100003,200000):
            p=int(p0)
            if p%3!=1 or any(b.denominator%p==0 for b in values):
                continue
            p3=p**3
            res=[(b.numerator%p3)*pow(b.denominator%p3,-1,p3)%p3 for b in values]
            if len(set(res))!=len(res): continue
            f.write(struct.pack('<ii',p,int(sp.primitive_root(p))))
            f.write(np.array(res,dtype='<i8').tobytes())
            accepted.append(p)
            if len(accepted)==nprimes:break
    assert len(accepted)==nprimes
    return accepted


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('binary',type=Path)
    ap.add_argument('coset',choices=['P','A','P+A','P-A','zero'])
    ap.add_argument('height',type=int)
    args=ap.parse_args()
    D,data=points(args.height,args.coset)
    B=sorted(data)
    with TemporaryDirectory() as tmp:
        f=Path(tmp)/'r.bin'
        ps=residues(f,B,23)
        print('coset',args.coset,'height',args.height,'points',len(B),'primes',*ps,flush=True)
        proc=subprocess.run([str(args.binary.resolve()),str(f)],check=True,capture_output=True,text=True)
        print(proc.stderr.strip())
    by_anchor=defaultdict(set)
    stats=Counter()
    for ln in proc.stdout.splitlines():
        i,j,k=map(int,ln.split()); v=B[i]
        q=root((B[j]-v)/(B[k]-v))
        if q is None: stats['noncube collision']+=1;continue
        stats['signed cube pairs']+=1
        by_anchor[i].add(tuple(sorted((j,k))))
        cols=[]
        for index,scale in [(j,F(1)),(k,q)]:
            b=B[index];r=root(b/v);s=root((1-b)/(1-v))
            assert r is not None and s is not None
            cols.extend([scale,scale*r,scale*s])
        if min(cols)>0 and len(set(cols))==6:
            stats['positive distinct pairs']+=1
    for i,pairs in by_anchor.items():
        indices=set(j for pair in pairs for j in pair)
        for tri in combinations(sorted(indices),3):
            if any(pair not in pairs for pair in combinations(tri,2)):continue
            stats['signed cube triples']+=1
            v=B[i];bs=[B[j] for j in tri];roots=[]
            for b in bs:
                q=root((bs[0]-v)/(b-v));r=root(b/v);s=root((1-b)/(1-v))
                assert all(t is not None for t in (q,r,s))
                roots.extend([q,q*r,q*s])
            assert all(roots[3*j+t]**3+roots[0]**3==roots[3*j]**3+roots[t]**3 for j in range(3) for t in range(3))
            if min(roots)>0 and len(set(roots))==9:
                stats['full positive grids']+=1
                print('GRID',roots,flush=True)
    print('verified',dict(sorted(stats.items())),flush=True)
    if args.coset=='P' and args.height>=1:assert stats['positive distinct pairs']>=1


if __name__=='__main__':
    main()
