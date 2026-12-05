"""Verify the three rank witnesses, saturation and the infinite-order boundary point."""
import json,sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
from sympy import primerange
packet=Path(__file__).resolve().parent.parent
sys.path.insert(0,str(packet))
for candidate in packet.glob('*/rank_bounds.py'):sys.path.append(str(candidate.parent))
from rank_bounds import bound
from free_index_specialization import pell

def qmod(x,p):return x.numerator*pow(x.denominator,-1,p)%p
def nonsquare(z):
    return z<0 or isqrt(z.numerator)**2!=z.numerator or isqrt(z.denominator)**2!=z.denominator
def rank_witness(pts,roots):
    cols=[]
    for x,y in pts:
        cols.append([x-e if x!=e else prod(e-f for f in roots if f!=e) for e in roots[:2]])
    witnesses=[]
    for mask in range(1,16):
        vals=[prod(col[i] for j,col in enumerate(cols) if (mask>>j)&1) for i in range(2)]
        assert any(map(nonsquare,vals))
        witnesses.append(next(i for i in range(2) if nonsquare(vals[i])))
    return [[str(v) for v in pair] for pair in cols],witnesses

def point_add(P,Q,roots):
    if not P:return Q
    if not Q:return P
    x,y=P;z,w=Q
    A=-sum(roots);B=sum(t*r for t,r in combinations(roots,2))
    if x==z:
        if y==-w:return None
        m=(3*x*x+2*A*x+B)/(2*y)
    else:m=(w-y)/(z-x)
    nx=m*m-A-x-z
    return nx,m*(x-nx)-y

def halved(X,Y,r):
    s=sum(x*y for x,y in combinations(r,2))
    return X+s,-Y-s*sum(r)

def audit(r):
    n,i,j,m=(r[k] for k in ['n','i','j','specialization'])
    d=n*n-1;A,S=pell(n,i);B,U=pell(n,j);w=1-d*m*m;C=F(2*m,w);V=F(1+d*m*m,w)
    a,b,c=F(A*A),F(B*B),C*C;D=a*b*c
    roots=tuple(map(F,r['roots']))
    rc=[B*C,A*C,-A*B];rr=[z*t for z,t in zip(rc,[S,U,V])]
    pts=[halved(0,D,rc),halved(D*d,D*S*U*V,rr)]
    pts=[(x*w*w,y*w**3) for x,y in pts]+[(roots[0],F(0)),(roots[1],F(0))]
    assert all(y*y==prod(x-e for e in roots) for x,y in pts)
    classes,rows=rank_witness(pts,roots)
    abc=[A*A*w*w,B*B*w*w,4*m*m];g=gcd(*abc);abc=tuple(sorted(x//g for x in abc))
    two=bound(abc,10**8,None)
    # The limiting point over Q(sqrt(d)) is tested on its rational quadratic twist.
    e=(F(0),F(-d*a),F(-d*b));x=F(a*b*d*d);y=F(a*b*S*U*d*d)
    assert y*y==prod(x-h for h in e)
    limit=None;pr=[]
    for p in primerange(5,200):
        es=[qmod(h,p) for h in e]
        if len(set(es))<3:continue
        count=1+sum(sum(1 for v in range(p) if v*v%p==prod(z-k for k in es)%p) for z in range(p))
        pr.append([int(p),count]);limit=count if limit is None else gcd(limit,count)
        if limit==4:break
    P=None
    for _ in range(limit):P=point_add(P,(x,y),e)
    assert P is not None
    return dict(n=n,i=i,j=j,specialization=m,rankUpper=two,kummerClasses=classes,nonsquareAt=rows,
                generators=[list(map(str,p)) for p in pts],boundaryTwistRoots=list(map(str,e)),boundaryPoint=list(map(str,(x,y))),
                boundaryGoodPrimeOrders=pr,boundaryMultiple=limit,boundaryMultipleX=str(P[0]))
if __name__=='__main__':
    for name in sys.argv[1:]:
        print(json.dumps(audit(json.load(open(name))),separators=(',',':')),flush=True)
