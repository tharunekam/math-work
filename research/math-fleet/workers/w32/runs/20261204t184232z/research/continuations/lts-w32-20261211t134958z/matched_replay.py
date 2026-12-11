#!/usr/bin/env python3
"""Exact fixed-mismatch signature witness replay."""
from simplex_rooks import primes,factor,mul,norm
from itertools import product
import json

def run(row):
    r,E=row['r'],row['rows'];m=(1<<r)-1;b=len(E);N=b*m;P=primes(5,N//2)+primes(1009,N-N//2);F=list(map(factor,P))
    cols=list(range(1,m+1)) if row['mode']=='disjoint-simplex' else [1<<(j%r) for j in range(m)]
    witness=[];checks=0
    for first in [0,1]:
        labels=set()
        for tail in product((0,1),repeat=b-1):
            if (first+sum(tail))%2:continue
            T=(first,)+tail;W=(1-first,)+tail
            for s in range(m+1):
                U=V=V2=z=w=(1,0)
                for k,(p,(x,y)) in enumerate(zip(P,F)):
                    i,j=divmod(k,m);bit=(s&cols[j]).bit_count()%2
                    ft=E[i][T[i]]==j+1;fw=E[i][W[i]]==j+1
                    a=(p,0) if ft else (x,y);bb=(p,0) if fw else (x,-y if bit else y)
                    z=mul(z,a);w=mul(w,bb)
                    if not bit and ft==fw:U=mul(U,a)
                    else:V=mul(V,a);V2=mul(V2,bb)
                label=((z[0]+w[0])**2+(z[1]+w[1])**2)//4
                residue=((V[0]+V2[0])**2+(V[1]+V2[1])**2)//4
                assert label==norm(U)*residue and residue>0 and label not in labels
                labels.add(label);checks+=1
        assert len(labels)==row['n']//2
        witness.append(labels)
    return dict(n=row['n'],mode=row['mode'],witness_each=[len(x) for x in witness],union_labels=len(witness[0]|witness[1]),exact_factorizations=checks)
if __name__=='__main__':
    rows=[json.loads(x) for x in open('overlap-results.jsonl')]
    print(json.dumps([run(x) for x in rows if x['mode'].startswith('disjoint-')],indent=2))
