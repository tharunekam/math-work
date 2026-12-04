"""Exact rational Gram row-space certificates after the modular rank screen."""
from itertools import combinations,combinations_with_replacement,product
from functools import lru_cache
from pathlib import Path
from collections import Counter
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix
import json,sys

triples=list(combinations(range(7),3))
mons=list(combinations_with_replacement(range(5),3))
idx={m:i for i,m in enumerate(mons)}
@lru_cache(None)
def times3(a,b,c):
    v=[0]*35
    for i,p in enumerate(a):
        if not p:continue
        for j,q in enumerate(b):
            if not q:continue
            for k,r in enumerate(c):
                if r:v[idx[tuple(sorted((i,j,k)))]]+=p*q*r
    return tuple(v)
unit=tuple(tuple(int(i==j) for i in range(5)) for j in range(5))
factors=unit+tuple(tuple(a-b for a,b in zip(unit[i],unit[j])) for i,j in combinations(range(5),2))
forbidden=[(ids,times3(*(factors[i] for i in ids))) for ids in combinations_with_replacement(range(len(factors)),3)]
def rows(word,indices):
    col=[[0]*8 for _ in range(8)]
    for q,(i,j) in enumerate(combinations(range(8),2)):col[i][j]=col[j][i]=int(word[q])
    g=[[tuple(unit[col[0][i]][v]+unit[col[0][j]][v]-(unit[col[i][j]][v] if i!=j else 0) for v in range(5)) for j in range(1,8)] for i in range(1,8)]
    out=[]
    for k in indices:
        a,b=triples[k//35],triples[k%35];z=[0]*35
        for t in range(3):
            u=times3(g[a[0]][b[t]],g[a[1]][b[(t+1)%3]],g[a[2]][b[(t+2)%3]])
            v=times3(g[a[0]][b[t]],g[a[1]][b[(t+2)%3]],g[a[2]][b[(t+1)%3]])
            for m in range(35):z[m]+=u[m]-v[m]
        out.append(z)
    return out
def main(path):
    for line in open(path):
        word,r,b,piv=line.split();r=int(r);b=int(b)
        if r+b==35:continue
        selected=list(map(int,piv.rstrip(',').split(',')))
        z=DomainMatrix.from_list(rows(word,selected),ZZ).nullspace().to_list()
        assert len(z)==35-r
        cert=next((i for i,f in forbidden if all(sum(c*v for c,v in zip(f,u))==0 for u in z)),None)
        print(json.dumps({'word':word,'rank_subset':r,'product':cert},sort_keys=True),flush=True)
if __name__=='__main__':main(sys.argv[1])
