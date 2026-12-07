"""Heuristic actual balanced mask search with a pinned triple. No optimality claim."""
from collections import defaultdict,Counter
from itertools import combinations
from math import gcd
from random import Random
import json

def search(R,blocks,n,seed=661,attempts=2500):
    P=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if x*x+y*y<=R*R]; L=len(P);zero=P.index((0,0)); rng=Random(seed)
    def cover(q):return q>0 and all(any(q%p==0 for p in b) for b in blocks)
    ok=[cover(q) for q in range(4*R*R+1)]; E=[0]*L
    def q(i,j):return (P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2
    # Use bytearrays for constructing row bitsets cheaply.
    for i,(x,y) in enumerate(P):
        row=bytearray((L+7)//8)
        for j,(u,v) in enumerate(P):
            if ok[(x-u)**2+(y-v)**2]:row[j//8]|=1<<(j%8)
        E[i]=int.from_bytes(row,'little')
    def indices(m):
        while m:
            b=m&-m;yield b.bit_length()-1;m^=b
    def mask(xs):return sum(1<<i for i in xs)
    def evaluate(A,B):
        S=sorted({q(i,j) for i in A for j in B});g=gcd(*S)
        if not all(cover(t//g) for t in S):return None
        return dict(K=len(S),A=[P[i] for i in A],B=[P[i] for i in B],gcd=g,palette=[t//g for t in S])
    by=defaultdict(list)
    for j in indices(E[zero]):by[q(zero,j)].append(j)
    anchors=[(bs, E[bs[0]]&E[bs[1]]&E[bs[2]]) for ys in by.values() for bs in combinations(ys,3)]
    anchors=[(bs,I) for bs,I in anchors if I.bit_count()>=n]; rng.shuffle(anchors)
    best=None;stats=Counter();stats['eligible_anchors']=len(anchors)
    for B0,I in anchors[:attempts]:
        stats['tried_anchors']+=1
        for repeat in range(3):
            A=[zero];J=E[zero];pool=I&~(1<<zero)
            # Build A, retaining n possible B. Mix high-degree and random choices.
            for _ in range(n-1):
                cand=list(indices(pool));rng.shuffle(cand);cand=cand[:60]
                opts=[(j,J&E[j]) for j in cand if (J&E[j]).bit_count()>=n]
                if not opts:break
                if repeat==0:i,J=max(opts,key=lambda ij:ij[1].bit_count())
                elif repeat==1:
                    S={q(a,b) for a in A for b in B0}
                    i,J=min(opts,key=lambda ij:(len({q(ij[0],b) for b in B0}-S),-ij[1].bit_count()))
                else:i,J=rng.choice(opts)
                A.append(i);pool&=~(1<<i)
            if len(A)<n:continue
            stats['A_extensions']+=1
            B=list(B0);J&=~mask(B0);S={q(i,j) for i in A for j in B}
            for _ in range(n-3):
                cand=list(indices(J));j=min(cand,key=lambda j:len({q(i,j) for i in A}-S));B.append(j);J&=~(1<<j);S.update(q(i,j) for i in A)
            stats['complete_candidates']+=1
            r=evaluate(A,B)
            if r:
                stats['primitive_complete']+=1
                if best is None or r['K']<best['K']:best=r
    return dict(R=R,blocks=blocks,n=n,stats=dict(stats),best=best)
if __name__=='__main__':
    records=[]
    for R in (20,28,36):
        for n in (4,6,8):
            r=search(R,((5,13,17),(29,37,41,53,61,73)),n);records.append(r);print(r,flush=True)
            with open('disk_results.json','w') as fh:json.dump(records,fh,indent=2)
