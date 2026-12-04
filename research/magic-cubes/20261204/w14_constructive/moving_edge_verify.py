"""Recover every edge, then test every three edges with one common endpoint."""
from collections import defaultdict,Counter
from functools import lru_cache
from itertools import combinations
from math import isqrt
import json,sys
from moving_edges import *
from weighted_completion_verify import verify
sys.set_int_max_str_digits(0)
D,H,L=map(int,sys.argv[1:])
pref=HERE/f'moving_{D}_{H}_{L}';off=indices(D)
@lru_cache(None)
def qpoint(i):
    q=linear(kernel,off[i]);x,y=q;r,s=rc(y+4*d),rc(y-4*d);N=r*r+r*s+s*s
    return q,r+s,N,coeffs[0]*N
@lru_cache(None)
def source(ns):return linear(bases[0],ns)
def bval(P):return (P[1]+4*d)/(8*d)
edges=set();cnt=Counter();neigh=defaultdict(set);examples={}
def admit(P,B):
    if P is None or B is None or P==B or P[1]==B[1]:return
    if rc((P[1]+4*d)/(p0[1]+4*d)) is None:return
    assert rc((B[1]+4*d)/(p0[1]+4*d)) is not None
    assert rc((B[1]-P[1])/c) is not None
    pair=tuple(sorted([P,B]));edges.add(pair)
    neigh[P].add(B);neigh[B].add(P)
for row in pref.with_suffix('.survivors').open():
    i,*ns=map(int,row.split());R=source(tuple(ns));q,A,N,lam=qpoint(i);x,y=q;cnt['sieved']+=1
    if R is None:
        # t=m-A=0 gives the zero cube and equal ordinates.
        cnt['origin']+=1;continue
    if R[1]==3*A*lam:
        # m=infinity gives P=O or -Q, in the trivial descent coset.
        cnt['pole']+=1;continue
    m=A+6*N/(R[1]/lam-3*A)
    h2=m**4-6*m*m*x-8*m*y-3*x*x
    if h2<0:continue
    h=F(isqrt(h2.numerator),isqrt(h2.denominator))
    if h*h!=h2:continue
    cnt['square chord']+=1
    for j in {h,-h}:
        u=(m*m-x+j)/2;v0=y-m*(u-x);P=(u,v0)
        assert v0**2==u**3+16*d*d
        B=add(P,q)
        admit(P,B)
        if P in neigh and B in neigh[P]:examples.setdefault(tuple(sorted([P,B])),(off[i],ns))
print('local and exact counts',dict(cnt),'edge count',len(edges),'degrees',sorted(map(len,neigh.values())),flush=True)
for pair,co in examples.items():
    P,B=pair;known={p0:'pivot',p1:'old1',p2:'old2'}
    print('edge',co,known.get(P,'new'),known.get(B,'new'),flush=True)
for P,nbs in neigh.items():
    a=bval(P)
    for group in combinations(nbs,3):
        bs=list(map(bval,group));qs=[rc((bs[0]-a)/(b-a)) for b in bs]
        assert None not in qs
        roots=[[q*rc(z) for q,z in zip(qs,zs)] for zs in (
            [F(1)]*3,[b/a for b in bs],[(1-b)/(1-a) for b in bs]
        )]
        print('candidate',str(roots),flush=True)
        if len(set(sum(roots,[])))==9 and min(sum(roots,[]))>0:
            raw={'kind':'additive_roots','roots':[[str(y) for y in rr] for rr in roots]}
            out=verify(raw);print('FULL VERIFIED WITNESS',out,flush=True)
            (HERE/'verified_witness.json').write_text(json.dumps(raw)+'\n')
