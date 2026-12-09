from inventory import F,f,excluded
from sympy import factorint
from math import gcd,isqrt
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
import json,sys,time
from functools import lru_cache
N=100000
phi=np.arange(N+1)
for p in range(2,N+1):
    if phi[p]==p:phi[p::p]-=phi[p::p]//p
primes=sorted(F)
@lru_cache(None)
def support(m):return set(map(int,factorint(f[m])))-{2}
P=np.array([p for p in range(182,N+1,2) if p not in excluded])
@lru_cache(None)
def tail(m):
    q=P//np.gcd(P,m);return np.append(np.minimum(1,np.where((m%2==1)|(q%4==0),2,1)/phi[q]),min(1,2/max(1,isqrt(N//(2*m)))))
@lru_cache(None)
def hist(p,m):
    v=F[p];l=len(v);return np.bincount([v[m*u%l] for u in range(l) if gcd(u,l)==1],minlength=1)/phi[l] if p<100000 else None
# Avoid enormous bincount for large primes: sparse exact distinct values only.
from collections import Counter
@lru_cache(None)
def cnt(p,m):
    v=F[p];l=len(v);return Counter(v[m*u%l] for u in range(l) if gcd(u,l)==1)

def solve(H,D,k,parity,maxm=72,condition=None):
    ms=[m for m in range(1,maxm+1) if int(m%3==0)==parity and len(support(m)-D)<=2]
    # Charge any odd prime dividing F_m outside D; for optional nonzero primes subtract its charge.
    charge=np.array([len(support(m)-D) for m in ms],float)
    optional=[p for p in primes if p not in H];forced=sorted(D);ps=forced+optional
    M=len(ms);J=len(ps);T=M+J;B=T+1;E=B+1;ET=E+len(optional);dim=ET+1
    # weights, V for each p, threshold, tail, excess each optional, excess tail
    c=np.zeros(dim);c[:M]=charge;c[M:M+len(forced)]=1;c[T]=k-len(forced);c[E:ET]=1;c[ET]=k
    ii=[];jj=[];vv=[];bb=[]
    def row(terms,rhs=0):
        i=len(bb);bb.append(rhs)
        for j,v in terms:
            if v:ii.append(i);jj.append(j);vv.append(v)
    for j,p in enumerate(ps):
        counts=[cnt(p,m) for m in ms];u=phi[len(F[p])]
        vals=set().union(*(c.keys() for c in counts))-{0}
        # Include the zero hit profile, representing all other possible nonzero residues.
        if p-1>len(vals):vals.add(-1)
        profiles={tuple((v.get(a,0)-(v.get(0,0) if p not in D else 0))/u for v in counts) for a in vals}
        if condition and p in condition:profiles={tuple((v.get(condition[p],0)-(v.get(0,0) if p not in D else 0))/u for v in counts)}
        for x in profiles:row([*(enumerate(x)),(M+j,-1)])
        if p not in D:row([(M+j,1),(T,-1),(E+j-len(forced),-1)])
    row([(B,1),(T,-1),(ET,-1)])
    Aeq=np.zeros((1,dim));Aeq[0,:M]=1
    bounds=[(0,None)]*M+[(-1,None)]*J+[(0,None)]*(dim-M-J)
    tails=np.stack([tail(m) for m in ms],axis=1)
    seen=set()
    # Separation loop over all even periods and analytic infinite tail.
    for _ in range(80):
        A=coo_matrix((vv,(ii,jj)),shape=(len(bb),dim)).tocsr()
        sol=linprog(c,A_ub=A,b_ub=bb,A_eq=Aeq,b_eq=[1],bounds=bounds,method='highs')
        assert sol.success,sol.message
        w=sol.x[:M];vs=tails@w;idx=int(vs.argmax());delta=vs[idx]-sol.x[B]
        if delta<1e-9:break
        if idx in seen:raise AssertionError((idx,delta))
        seen.add(idx);row([*(enumerate(tails[idx])),(B,-1)])
    else:raise AssertionError('too many cuts')
    # rational rounding at fixed denominator; actual certificate checked exactly later
    W=100000;ww=np.rint(w*W).astype(int);assert ww.sum()>0
    return sol.fun,[[m,int(z)] for m,z in zip(ms,ww) if z],len(seen)

if __name__=='__main__':
    parity=int(sys.argv[1]);k=int(sys.argv[2]);H=list(map(int,sys.argv[3:])) or ([3,5,17,19,61] if parity else [3,5,7,13,17,11]);out=[];t=time.monotonic()
    for mask in range(1<<len(H)):
        D={p for j,p in enumerate(H) if mask>>j&1};v,w,c=solve(H,D,k,parity);out.append([mask,v,w,c]);print(mask,round(v,8),w,c,flush=True)
    print('fail',[(m,v) for m,v,w,c in out if v>=2.99999],'wall',time.monotonic()-t,flush=True)
    json.dump(dict(parity=parity,k=k,anchors=H,leaves=out),open(f'discover-{parity}-{k}.json','w'))
