"""Exact projective equivalence of completed hypersurface sections at an exterior pivot."""
from pathlib import Path
from itertools import permutations,product
from collections import Counter
import json
import numpy as np
def actions():
    classes=json.loads(Path('four-max-orbits.json').read_text())
    X=json.loads(Path('fifteen-arrays.json').read_text())[0][2]
    D=np.array([[(v//3**j)%3 for j in range(6)]for v in range(729)],dtype=np.int16)
    powers=3**np.arange(6);can=lambda B:np.minimum((B%3)@powers,((-B)%3)@powers)
    phys=can(D[X]);target=set(phys);stabs=[[]for _ in classes]
    Q=[q for q in product(range(3),repeat=4)if(q[0]*q[3]-q[1]*q[2])%3]
    for p in permutations(range(4)):
        for sign in product((1,2),repeat=3):
            M=np.zeros((6,6),dtype=np.int16);M[list(p),np.arange(4)]=[1,*sign]
            for mat in Q:
                M[4:,4:]=np.array(mat).reshape(2,2)
                J=can(D[phys]@M)
                if set(J)!=target:continue
                mapping=can(D@M).tolist()
                for j,(hs,n) in enumerate(classes):
                    if {J[i] for i in hs}=={phys[i]for i in hs}:stabs[j].append(mapping)
    return stabs
def normalize(line,stabs):
    raw=list(map(int,line.split()));src,orb,t=raw[:3];known=raw[3:23];Q=[raw[i:i+4] for i in range(23,47,4)]
    def signature(g):
        return (orb,tuple(sorted(g[v]for v in known)),tuple(sorted(tuple(sorted(g[v]for v in quad))for quad in Q)))
    return min(signature(g)for g in stabs[orb])
if __name__=='__main__':
    import sys
    files=Path(sys.argv[1] if len(sys.argv)>1 else 'outside-low.tsv')
    stabs=actions();groups={}
    blob=files.read_bytes()
    for i,r in enumerate(blob.splitlines(keepends=True)):
        if not r.endswith(b'\n'):continue
        key=normalize(r,stabs);groups.setdefault(key,[]).append(i)
    output=Path(sys.argv[2] if len(sys.argv)>2 else 'section-orbits.json')
    output.write_text(json.dumps(list(groups.values()),separators=(',',':'))+'\n')
    print(len(groups),sum(map(len,groups.values())),Counter(map(len,groups.values())))
