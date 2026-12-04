"""Vary the third row and third column of numerical Picard base cores."""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from math import gcd
from pathlib import Path

import numpy as np
from sympy import integer_nthroot, primerange

def add(P,Q,p=0):
    if P is None: return Q
    if Q is None: return P
    x,y=P; u,v=Q
    if x==u:
        if (y+v)%p==0 if p else y==-v:return None
        a,b=3*x*x,2*y
    else:a,b=v-y,u-x
    s=(a*pow(b%p,-1,p))%p if p else a/b
    z=(s*s-x-u)%p if p else s*s-x-u
    h=s*(x-z)-y
    return (z,h%p if p else h)

def neg(P,p=0):
    if P is None:return None
    return P[0],(-P[1])%p if p else -P[1]

def mul(i,P,p=0):
    if i<0:return mul(-i,neg(P,p),p)
    R=None
    while i:
        if i%2:R=add(R,P,p)
        P=add(P,P,p);i//=2
    return R

def red(a,p):
    return a.numerator*pow(a.denominator%p,-1,p)%p

def point(l,h):
    d=h**3-l**3
    return 12*d/(h-l),36*d*(h+l)/(h-l)

def roots(P,d):
    if P is None or P[0]==0:return None
    x,y=P
    return (y-36*d)/(6*x),(y+36*d)/(6*x)

def models(t):
    u=t*t;f=u*u+22*u-135
    def A(x):
        return 4*(u-4*x+7)*(u+27),8*(u+27)*(u*u-6*x**3+30*u-98*x+81)
    return 4*f,A(t),A(-t)

def signed_points(t):
    d,a,b=models(t)
    out=[]
    for i,j in [(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2)]:
        P=add(mul(i,a),mul(j,b)); z=roots(P,d)
        if z is None:continue
        if max(z)<0:i,j,P,z=-i,-j,neg(P),(-z[1],-z[0])
        if min(z)>0:out.append(((i,j),P,z))
    return d,a,b,out

def local_table(A,B,d,indices,p):
    n=max(max(abs(i),abs(j)) for i,j in indices)
    first={i:mul(i,A,p) for i in range(-n,n+1)}
    second={i:mul(i,B,p) for i in range(-n,n+1)}
    val=[]
    for i,j in indices:
        P=add(first[i],second[j],p)
        if P is None or P[0]==0:val.append(-1);continue
        a=(P[1]-36*d)*pow((6*P[0])%p,-1,p)%p
        val.append(pow(a,3,p))
    return np.array(val,dtype=np.int64)

def filter_core(d,a,b,one,two,cap,primes):
    (ij,_,(l1,h1)),(kl,_,(l2,h2))=one,two
    g=l2**3-l1**3
    if not g or len({l1,l2,h1,h2})<4:return []
    P,Q=point(l1,l2),point(h1,h2)
    totals=[(i,j) for i in range(-cap,cap+1) for j in range(-cap,cap+1) if i or j]
    ri=[e for e in totals if e not in [ij,kl]];ci=[e for e in totals if e not in [(1,0),(0,1)]]
    nr,nc=len(ri),len(ci)
    v=np.arange(nr*nc,dtype=np.int64)
    for p in primes:
        try:
            ds,gs=red(d,p),red(g,p); x0=red(l1,p)
            if not ds or not gs:continue
            aa,bb,pp,qq=[tuple(red(z,p) for z in pt) for pt in [a,b,P,Q]]
        except ValueError:continue
        ra=local_table(aa,bb,ds,ri,p)[v//nc]
        ca=local_table(pp,qq,gs,ci,p)[v%nc]
        cube=np.zeros(p,dtype=bool);cube[[pow(i,3,p) for i in range(p)]]=True
        v=v[(ra<0)|(ca<0)|cube[(ra+ca-pow(x0,3,p))%p]]
        if not len(v):break
    return [(ri[k//nc],ci[k%nc]) for k in v]

def verify(d,a,b,one,two,res):
    l1,h1=one[2];l2,h2=two[2]
    P,Q=point(l1,l2),point(h1,h2);g=l2**3-l1**3
    row_cache={};col_cache={};out=[]
    fixed={l1,h1,l2,h2}
    for (i,j),(k,l) in res:
        if (i,j) not in row_cache:
            row_cache[i,j]=roots(add(mul(i,a),mul(j,b)),d)
        row=row_cache[i,j]
        if row is None or min(row)<=0 or fixed.intersection(row):continue
        if (k,l) not in col_cache:
            col_cache[k,l]=roots(add(mul(k,P),mul(l,Q)),g)
        col=col_cache[k,l]
        if col is None or min(col)<=0 or fixed.intersection(col):continue
        r,h=row;c,v=col
        q=r**3+c**3-l1**3
        vals=[l1,h1,c,l2,h2,v,r,h]
        if q<=0 or len(set(vals))!=8:continue
        m,ok=integer_nthroot(q.numerator,3)
        if not ok:continue
        n,ok=integer_nthroot(q.denominator,3)
        if ok and F(m,n) not in vals:
            z=F(m,n);assert (v**3-c**3)==g and z**3-r**3==c**3-l1**3
            out.append((i,j,k,l,[str(s) for s in vals+[z]]))
    return out

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('height',type=int);parser.add_argument('cap',type=int);parser.add_argument('--single',type=F);parser.add_argument('--max-cores',default=100000,type=int)
    args=parser.parse_args()
    ts=[args.single] if args.single is not None else sorted({F(i,j) for i in range(1,args.height+1) for j in range(1,args.height+1) if gcd(i,j)==1},key=lambda t:(max(t.numerator,t.denominator),t))
    primes=[p for p in primerange(97,2500) if p%3==1][:72]
    counts=[0,0,0,0]
    for t in ts:
        d,a,b,ps=signed_points(t)
        for one,two in combinations(ps,2):
            if counts[0]>=args.max_cores:break
            if len(set(one[2]+two[2]))<4:continue
            n=(2*args.cap+1)**2-1
            # ri/ci lose one candidate per old generator in the box.
            nr=n-sum(max(map(abs,x[0]))<=args.cap for x in [one,two]);nc=n-2
            res=filter_core(d,a,b,one,two,args.cap,primes)
            ans=verify(d,a,b,one,two,res)
            counts=[counts[0]+1,counts[1]+nr*nc,counts[2]+len(res),counts[3]+len(ans)]
            if ans:print('CANDIDATE',str(t),one[0],two[0],ans,flush=True)
        if counts[0]//25!=(counts[0]-len(ps)*(len(ps)-1)//2)//25:print('progress',str(t),counts,flush=True)
        if counts[0]>=args.max_cores:break
    print("height cap single cores coefficient_pairs local_survivors verified_distinct_positive",args.height,args.cap,args.single,*counts,flush=True)
