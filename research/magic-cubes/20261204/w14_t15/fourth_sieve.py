"""Test the three-dimensional projected diagonal-cubic subgroup using circular residue tables."""
from fractions import Fraction as F
from math import prod
from pathlib import Path
from itertools import product
import sys
import numpy as np
from sympy import factorint,primerange,integer_nthroot
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'w14_cubic_trace/after10'))
from picard_corner_search import add,mul,red
L=(226456877,1023254724,1426725294); U=(1009574597,1278295554,1576954824)
a=L[1]**3-L[0]**3;b=L[2]**3-L[1]**3;c=a+b
h=prod(int(q)**(int(e)//3) for q,e in factorint(a*b*c).items())
d=a*b*c//h**3
def weighted(z):
    s,t=F(z[0],z[1]),F(z[2],z[1]); beta=b*s**3/c
    xy=(-4*d*h*s*t/c,4*d*(2*beta-1))
    assert xy[1]**2==xy[0]**3+16*d*d
    return xy
G=[weighted(z) for z in ((1,1,1),L,U)]
coeff=F(8*d*a*b,c)
def rc(q):
    m,j=integer_nthroot(abs(q.numerator),3);n,k=integer_nthroot(q.denominator,3)
    if j and k:return F((-m if q<0 else m),n)
def pts(ks):
    T=None
    for i,q in zip(ks,G):T=add(T,mul(i,q))
    return T
def local(p):
    if 6*a*b*c%p==0:return
    try:
        gg=[tuple(red(v,p) for v in q) for q in G]
        y0=gg[0][1];k=red(coeff,p)
    except ValueError:return
    sq={y*y%p:y for y in range(p)}
    ps=[(x,sq[v]) for x in range(p) if (v:=(x**3+16*d*d)%p) in sq]
    N=1+sum(1 if y==0 else 2 for x,y in ps)
    factors=factorint(N)
    g=next((p0 for p0 in ps if all(mul(N//s,p0,p) is not None for s in factors)),None)
    if g is None:return
    logs={};z=None
    approved=[];cubes={pow(x,3,p) for x in range(p)}
    for i in range(N):
        logs[z]=i
        approved.append(z is None or z[1]==y0 or k*pow((y0-z[1])%p,-1,p)%p in cubes)
        z=add(z,g,p)
    assert z is None and len(logs)==N
    return N,tuple(logs[q] for q in gg),np.array(approved,dtype=bool)
def run(cap):
    n=2*cap+1
    tables=[]
    for p in primerange(7,3500):
        if p%3!=1:continue
        table=local(int(p))
        if table is not None:tables.append(table)
        if len(tables)==48:break
    print('cap',cap,'cyclic ordinary reductions',len(tables),flush=True)
    kept=[]
    ij=np.arange(n*n)
    ct=0
    for i in range(-cap,cap+1):
        v=ij[(i+ij//n-cap+ij%n-cap)%3==1]
        ct+=len(v)
        for N,(g0,g1,g2),approved in tables:
            idx=(i*g0+(v//n-cap)*g1+(v%n-cap)*g2)%N
            v=v[approved[idx]]
            if not len(v):break
        kept.extend((i,int(j//n-cap),int(j%n-cap)) for j in v)
    print('descent-coset coefficients',ct,'local survivors',len(kept),kept,flush=True)
    for ns in kept:
        P=pts(ns)
        if P is None or P[1]==G[0][1]:print('excluded pole',ns);continue
        Z=rc(coeff/(G[0][1]-P[1]))
        if Z is None:continue
        h1=F(P[1]+4*d,8*d)
        s,t=rc(c*h1/b),rc(c*(1-h1)/a)
        assert s is not None and t is not None
        vals=[s*Z,Z,t*Z]; assert vals[1]**3-vals[0]**3==a and vals[2]**3-vals[1]**3==b
        print('exact column',ns,vals,flush=True)
        if min(vals)>0 and len(set([*L,*U,*vals]))==9:
            sys.path.insert(0,str(here.parent/'root'));from verify_cube_witness import verify
            raw={'kind':'additive_roots','roots':[[str(l),str(u),str(z)] for l,u,z in zip(L,U,vals)]}
            print('FULL',verify(raw))
if __name__=='__main__':run(int(sys.argv[1]))
