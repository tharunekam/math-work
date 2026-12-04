from ast import literal_eval
from collections import defaultdict
from itertools import product
from functools import reduce
from math import gcd
import re
from pathlib import Path

import numpy as np
from sympy import divisor_count, divisors, factorint, primerange
from columns import COLUMNS

def order_options():
    out=defaultdict(set)
    for s in Path('cutoffs.log').read_text().splitlines():
        m=re.fullmatch(r'prime (\d+) class (\d+) group (\[.*?\]) admissible large indices (\[.*\])',s)
        prime,exponent=int(m[1]),literal_eval(m[3])[0]
        assert literal_eval(m[4]) == [int(d) for d in divisors(exponent//3) if d>12]
        out[prime].update(literal_eval(m[4]))
    return out

def signed_indices(c,order):
    assert reduce(gcd,c)==1
    possible=[]
    for i in range(3):
        a,b=c[(i+1)%3],c[(i+2)%3]
        sup=set()
        for p,e in factorint(gcd(a,b)).items():
            if p%3==1 and (a//p**e)%p and (b//p**e)%p:
                assert p in order
                sup.update(order[p])
        possible.append(sup)
    large=set.union(*possible)
    pool=set(range(1,13))
    for m in large: pool.update(divisors(m))
    cand=[]
    for v in product(pool,repeat=3):
        if len(set(v))!=3 or reduce(gcd,v)!=1: continue
        if any(a>12 and a not in possible[i] and not any(v[j]%a==0 for j in range(3) if j!=i) for i,a in enumerate(v)):continue
        for s,t in product((1,-1),repeat=2):cand.append((v[0],s*v[1],t*v[2]))
    return np.array(sorted(cand),dtype=np.int64), list(map(sorted,possible))

def add(P,Q,q):
    if P is None:return Q
    if Q is None:return P
    x,y=P; u,v=Q
    if x==u and (v+y)%q==0:return None
    slope=(3*x*x*pow(2*y,-1,q) if x==u else (y-v)*pow(x-u,-1,q))%q
    nx=(slope*slope-x-u)%q
    return nx,(slope*(x-nx)-y)%q

def finite(q):
    pts=[None]
    for y in range(q):
        x=pow((y*y+432)%q,pow(3,-1,q-1),q)
        pts.append((x,y))
    assert len(pts)==q+1 and len(set(pts))==q+1
    for P in pts[1:]:
        A=[None];Q=P
        while Q is not None:
            A.append(Q);Q=add(Q,P,q)
        if len(A)==q+1: break
    assert len(A)==q+1 and len(set(A))==q+1
    return np.array([-1 if R is None or R[0]==0 else (R[1]-36)*pow(6*R[0],-1,q)%q for R in A])

def sift(idx,c,q):
    c=np.array([a%q for a in c]);a,b,d=idx.T
    keep=(a%q==0)|(b%q==0)|(d%q==0)
    # Positive valuation of the new gap, at the common infinity flex.
    keep|=((a*c[0]-b*c[1])%q==0)&((a*c[0]-d*c[2])%q==0)
    # Negative valuation, at the unique rational zero of L.
    keep|= ((a-b)%3==0)&((a-d)%3==0)&(a%3!=0)&((a*c[1]-b*c[0])%q==0)&((a*c[2]-d*c[0])%q==0)
    vals=finite(q);A=idx%(q+1)
    for k in range(1,q+1):
        u,v,w=vals[(A*k)%(q+1)].T
        keep|=(u>0)&(v>0)&(w>0)&((u*c[1]-v*c[0])%q==0)&((u*c[2]-w*c[0])%q==0)
    return idx[keep]

if __name__=='__main__':
    opts=order_options()
    for tag,cols in COLUMNS.items():
        assert len({b**3-a**3 for a,b in zip(*cols)})==1 and len(set(sum(cols,())))==6
        for j,C in enumerate(cols):
            c=tuple(x//reduce(gcd,C) for x in C)
            idx,ma=signed_indices(c,opts)
            print('column',tag,j,'primitive',c,'maximal indices above 12',ma,'signed triples',len(idx),flush=True)
            for q in primerange(5,2000):
                if q%3!=2 or any(v%q==0 for v in c):continue
                idx=sift(idx,c,q)
                print('prime',q,'remaining',len(idx),flush=True)
                if not len(idx): break
            assert len(idx)==0, idx
