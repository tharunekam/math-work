#!/usr/bin/env python3
"""Independent integer Gaussian coordinate replay of the 16-pair seed and free-row transport."""
from math import isqrt, gcd, prod
from hashlib import sha256
from itertools import product
import json
P0 = [5,13,17,29,37,41,53,61,73,89,97,101,109,1009,1013,1021,1033,1049,1061,1069,1093,1097,1109,1117,1129,1153,1181]
SEED = [[[[5,0],[20,0]],[[6,2],[23,2]]],[[[9,0],[24,0]],[[10,2],[27,2]]],[[[48,0],[33,0]],[[51,2],[34,2]]],[[[60,0],[45,0]],[[63,2],[46,2]]],[[[80,0],[65,0]],[[83,2],[66,2]]],[[[92,0],[77,0]],[[95,2],[78,2]]],[[[101,0],[116,0]],[[102,2],[119,2]]],[[[105,0],[120,0]],[[106,2],[123,2]]],[[[144,0],[129,0]],[[147,2],[130,2]]],[[[156,0],[141,0]],[[159,2],[142,2]]],[[[165,0],[180,0]],[[166,2],[183,2]]],[[[169,0],[184,0]],[[170,2],[187,2]]],[[[197,0],[212,0]],[[198,2],[215,2]]],[[[201,0],[216,0]],[[202,2],[219,2]]],[[[240,0],[225,0]],[[243,2],[226,2]]],[[[252,0],[237,0]],[[255,2],[238,2]]]]

def factor(p):
    for a in range(1,isqrt(p)+1,2):
        b = isqrt(p-a*a)
        if b % 2 == 0 and a*a+b*b == p:
            return a,b
    raise ValueError(p)

def run(ext):
    rows = [(1,2)]*4+[(1,3)]*4+[None]+([(1,2),(1,3)] if ext else [])
    P = P0+([1201,1213,1217,10009,10037,10061] if ext else [])
    F = list(map(factor,P)); Q=prod(P)
    C = range(4 if ext else 1)
    Atypes = sorted({e[0][0] for pair in SEED for e in pair})
    Btypes = sorted({e[1][0] for pair in SEED for e in pair})
    assert set(Atypes).isdisjoint(Btypes)
    def point(t,a,c,sign):
        x,y=1,0
        for k,(p,(u,v)) in enumerate(zip(P,F)):
            i,j=divmod(k,3);j+=1
            bit=(t>>i)&1 if i<8 else (c>>(i-9))&1 if i>8 else 0
            if rows[i] is not None and rows[i][bit]==j:
                u,v=p,0
            elif (a&j).bit_count()%2:
                v=-v
            x,y=x*u-y*v,x*v+y*u
        assert x%2==1 and y%2==0
        return (sign*x-1)//2,sign*y//2
    A={key:point(*key,1) for key in product(Atypes,range(4),C)}
    B={key:point(*key,-1) for key in product(Btypes,range(4),C)}
    n=len(A); assert len(set(A.values())|set(B.values()))==2*n
    def dist(a,b): return (a[0]-b[0])**2+(a[1]-b[1])**2
    labels=set(); g=0
    for x in A.values():
        for y in B.values():
            d=dist(x,y);assert d>0;labels.add(d);g=gcd(g,d)
    witnesses=set()
    for pair in SEED:
        for c in C:
            x,y=[dist(A[(*e[0],c)],B[(*e[1],c)]) for e in pair]
            assert x==y and x in labels and x not in witnesses
            witnesses.add(x)
    assert len(labels)=={128:16368,512:262080}[n]
    assert g==1 and len(witnesses)=={128:16,512:64}[n]
    return dict(n=n,complete_edges=n*n,K=len(labels),gcd=g,supports=len({gcd(d,Q) for d in labels}),witness_labels=len(witnesses),palette_sha256=sha256(('\n'.join(map(str,sorted(labels)))+'\n').encode()).hexdigest())

if __name__=='__main__':
    print(json.dumps([run(False),run(True)],indent=2))
