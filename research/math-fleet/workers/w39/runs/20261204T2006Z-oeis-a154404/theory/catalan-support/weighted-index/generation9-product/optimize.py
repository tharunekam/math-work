#!/usr/bin/env python3
"""Floating-point search for exact integer mixed-parity averaging certificates.
The separate audit verifies the rounded weights with exact arithmetic.
"""
import math, sys, json, time
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from sympy import primerange

@lru_cache(None)
def inventory(D,L):
    primes=list(map(int,primerange(2,L+1)))
    a,b=0,1; seen=1; known=[]; unknown=[]
    for P in range(1,D+1):
        a,b=b,a+b; n=math.gcd(a,b-1); old=n
        while (g:=math.gcd(n,seen))>1:n//=g
        seen*=old
        if P%2: assert n==1 or n==2;continue
        for p in primes:
            if n==1:break
            if n%p==0:
                while n%p==0:n//=p
                if p!=2:known.append((p,P))
        u=0;z=L+1
        while z<=n:u+=1;z*=L+1
        if u:unknown.append((P,u))
    return known,unknown

def buckets(p,P):
    a,b=0,1; d=defaultdict(list)
    for i in range(P):
        d[a].append(i);a,b=b,(a+b)%p
        assert i==P-1 or (a,b)!=(0,1)
    assert (a,b)==(0,1)
    return list(d.values())

def tail_periods(B,D):
    # Types for even P, grouped by (gcd(B,P), P mod 4, (P/2) mod gcd).
    # All types repeat with period 2B. Every later member has greater denominator.
    types={}
    for P in range(D+2-(D%2),D+2*B+1,2):
        g=math.gcd(B,P);key=(g,P%4,(P//2)%g)
        types.setdefault(key,P)
    return sorted(types.values())

class Model:
    def __init__(self,B):
        self.B=B;self.obj=[0.]*B;self.ub=[];self.eq=[];self.bounds=[(0,None)]*B;self.m={B:list(range(B))}
        self.add_eq({i:1 for i in range(B)},1)
    def var(self,c=0):
        i=len(self.obj);self.obj.append(c);self.bounds.append((0,None));return i
    def add_ub(self,c,b=0):self.ub.append((c,b))
    def add_eq(self,c,b=0):self.eq.append((c,b))
    def marginal(self,g):
        if g not in self.m:
            vs=[self.var() for _ in range(g)];self.m[g]=vs
            for j,v in enumerate(vs):self.add_eq({v:-1,**{i:1 for i in range(j,self.B,g)}},0)
        return self.m[g]
    def mat(self,rows):
        rr=[];cc=[];dd=[];rhs=[]
        for r,(d,b) in enumerate(rows):
            rhs.append(b)
            for c,x in d.items():rr.append(r);cc.append(c);dd.append(x)
        return coo_matrix((dd,(rr,cc)),shape=(len(rows),len(self.obj))).tocsr(),np.array(rhs)
    def period_bound(self,P):
        g=math.gcd(self.B,P);m=self.marginal(g);f=g/P
        e,o=self.var(),self.var()
        for parity,v in [(0,e),(1,o)]:
            pairs=set()
            for i in range(parity,g,2):
                if parity:j=(-i)%g
                elif P%4==0:j=(P//2-i)%g
                else:j=None
                inds=tuple(sorted([m[i]]+([] if j is None else [m[j]])))
                pairs.add(inds)
            for inds in pairs:
                d={k:n*f for k,n in Counter(inds).items()};d[v]=-1;self.add_ub(d)
        return e,o

def solve(B,D,L,K,target):
    known,unknown=inventory(D,L); m=Model(B)
    # Opposite value parity: F_i even iff 3|i. Each such index needs >=3 hits;
    # same-value parity requires >=1 odd hit by singleton Catalan support at 2.
    for i in range(B):
        if ((i%3!=0)!=bool(target)):m.obj[i]=-2
    theta=m.var(K)
    def top(y,mult):
        u=m.var(mult);m.add_ub({y:1,theta:-1,u:-1})
    for p,P in known:
        g=math.gcd(B,P);ms=m.marginal(g);y=m.var();f=g/P
        for bucket in buckets(p,P):
            d={k:n*f for k,n in Counter(ms[i%g] for i in bucket).items()};d[y]=-1;m.add_ub(d)
        top(y,1)
    for P,u in unknown:
        e,o=m.period_bound(P);y=m.var();m.add_ub({e:1,o:1,y:-1});top(y,u)
    tail=m.var()
    for P in tail_periods(B,D):
        e,o=m.period_bound(P);m.add_ub({e:1,o:1,tail:-1})
    top(tail,K)
    print('LP',B,D,L,K,target,'known',len(known),'unknown',sum(u for _,u in unknown),'vars',len(m.obj),'ub',len(m.ub),'eq',len(m.eq),flush=True)
    A,b=m.mat(m.ub); E,f=m.mat(m.eq)
    sol=linprog(m.obj,A_ub=A,b_ub=b,A_eq=E,b_eq=f,bounds=m.bounds,method='highs',options={'time_limit':90})
    if sol.x is None:print('FAIL',sol.message,flush=True);return None
    w=np.rint(sol.x[:B]*10**10).astype(np.int64).tolist()
    opp=sum(w[i] for i in range(B) if ((i%3!=0)!=bool(target)))/sum(w)
    print('RESULT',sol.status,sol.message,'objective minus 1',sol.fun-1,'opposite mass',opp,'weights nonzero',sum(x!=0 for x in w),flush=True)
    out={'B':B,'D':D,'L':L,'K':K,'target_parity':target,'weights':w,'solver_objective_minus_1':float(sol.fun-1),'solver_status':sol.status}
    with open(f'weights-{B}-{K}-{target}.json','w') as h:json.dump(out,h,separators=(',',':'))
    return out
if __name__=='__main__':
    solve(*map(int,sys.argv[1:]))
