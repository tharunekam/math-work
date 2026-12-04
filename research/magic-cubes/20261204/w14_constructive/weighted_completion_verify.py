"""Certify the whole admissible coset and reconstruct every sieve survivor."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import sys
from sympy import factorint,integer_nthroot
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'highrank_after6'))
sys.path.insert(0,str(here.parent/'root'))
from verify_cube_witness import verify
def add(a,b):
    if a is None:return b
    if b is None:return a
    x,y=a;u,v=b
    if x==u and y==-v:return None
    slope=(3*x*x/(2*y) if a==b else (v-y)/(u-x))
    w=slope*slope-x-u
    return w,slope*(x-w)-y
def mul(a,n):
    if n<0:return mul((a[0],-a[1]),-n)
    v=None
    while n:
        if n%2:v=add(v,a)
        n//=2
        if n:a=add(a,a)
    return v
def rc(q):
    n,a=integer_nthroot(abs(q.numerator),3);d,b=integer_nthroot(q.denominator,3)
    return F((-1 if q<0 else 1)*n,d) if a and b else None
def cl(q):
    return {p:e%3 for p,e in factorint(q.numerator*q.denominator**2).items() if e%3}
def main():
    lines=(here/'weighted_rank4_model.tsv').read_text().splitlines()
    d=int(lines[0]); p0,p1,p2,k1,k2,k3,g=[tuple(F(s) for s in row.split()) for row in lines[1:]]
    low=list(map(F,[81,145,300]));hi=list(map(F,[456,460,495]))
    assert len(set(x**3-y**3 for x,y in zip(hi,low)))==1
    v=(low[2]**3-low[1]**3)/(low[2]**3-low[0]**3)
    alpha=lambda P:P[1]+4*d
    assert all(rc(alpha(p)/alpha(p0)) is not None for p in (p1,p2))
    assert rc(alpha(g)) is not None
    T=(F(0),F(4*d)); A,B=cl(alpha(p0)),cl(alpha(T))
    assert all(any((i*A.get(p,0)+j*B.get(p,0))%3 for p in set(A)|set(B)) for i,j in product(range(3),repeat=2) if i or j)
    print('independent isogeny-descent valuation vectors for pivot and torsion',A,B)
    assert k1==add(p1,mul(p0,-1)) and k2==add(p2,mul(p0,-1)) and k3==mul(p0,3)
    assert all(y*y==x**3+16*d*d for x,y in (p0,p1,p2,k1,k2,k3,g))
    assert (p0[1]+4*d)/(8*d)==v
    for line in (here/'weighted_rank4_candidates.tsv').read_text().splitlines():
        co=list(map(int,line.split())); P=p0
        for n,K in zip(co,[k1,k2,k3,g],strict=True):P=add(P,mul(K,n))
        if P is None:print(co,'infinity');continue
        u=(P[1]+4*d)/(8*d);a=rc(u/v);b=rc((1-u)/(1-v))
        if a in (None, F(1)) or b is None:print(co,'pivot or missing ratios');continue
        center=rc((low[1]**3-low[0]**3)/(1-a**3))
        if center is None:print(co,'missing scale');continue
        third=[center*a,center,center*b];print(co,'third roots',list(map(str,third)))
        if min(third)<=0 or len(set(low+hi+third))!=9:continue
        raw={'kind':'additive_roots','roots':list(map(list,zip(map(str,low),map(str,hi),map(str,third))))}
        ans=verify(raw);print('FULL VERIFIED WITNESS',ans,flush=True)
        (here/'verified_witness.json').write_text(json.dumps(raw)+'\n')
if __name__=='__main__':main()
