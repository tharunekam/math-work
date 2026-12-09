"""Second exact compressed certificate for even cutoff thirteen.
Independent fast-doubling marginals, numeric-prime subset search, and binary counters."""
from verify27 import F
from collections import Counter
from fractions import Fraction as Q
from math import gcd,lcm,prod
from functools import reduce
import json
from functools import lru_cache

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a

ms=(1,2);ww=(1,4);k=13;tail=Q(7,120)
tables={}
rows_cache={p:[[fib(m*u%len(v),p) for u in range(len(v))] for m in ms] for p,v in F.items()}
for p,v in F.items():
    P=len(v);us=[u for u in range(P) if gcd(u,P)==1];c=Counter()
    for u in us:
        for m,w in zip(ms,ww):c[fib(m*u,p)]+=w
    assert c[0]==0
    d={a:Q(n,5*len(us)) for a,n in c.items() if Q(n,5*len(us))>tail}
    if d:tables[p]=d
D=lcm(tail.denominator,*(v.denominator for d in tables.values() for v in d.values()))
num={p:{a:int(x*D) for a,x in d.items()} for p,d in tables.items()};mx={p:max(d.values()) for p,d in num.items()};b=int(tail*D);pseq=sorted(tables)
# Include/exclude enumeration in numeric-prime order, unlike primary descending weight order.
def subsets(i,pp,mass,emit):
    j=k-len(pp)
    if emit and mass+j*b>=3*D:yield pp,j,mass
    if not j or i==len(pseq):return
    ub=sorted((mx[p] for p in pseq[i:]),reverse=True)[:j]
    if mass+sum(ub)+(j-len(ub))*b<3*D:return
    p=pseq[i]
    yield from subsets(i+1,pp+[p],mass+mx[p],True)
    yield from subsets(i+1,pp,mass,False)
# binary addition of four bitplanes, with no carries between independent sample positions
# (13 is smaller than 16).
def add(v,w):
    z=[];carry=0
    for a,b in zip(v,w):
        z.append(a^b^carry);carry=(a&b)|(a&carry)|(b&carry)
    assert not carry
    return tuple(z)
def inc(v,w):
    z=[]
    for a in v:z.append(a^w);w&=a
    assert not w
    return tuple(z)
ns=Counter();visited=Counter();pruned=Counter()
for pp,j,mass in subsets(0,[],0,True):
    ns[j]+=1;L=lcm(6,*(len(F[p]) for p in pp));B=mass+j*b-3*D
    opts={p:[(a,mx[p]-x) for a,x in num[p].items() if mx[p]-x<=B] for p in pp}
    masks={};possible={}
    if j:
        # Independently construct the full unit mask by trial division and geometric repetition.
        x=L;factors=[];d=2
        while d*d<=x:
            if x%d==0:
                factors.append(d)
                while x%d==0:x//=d
            d+=1
        if x>1:factors.append(x)
        whole=(1<<L)-1
        unit=whole
        for q in factors:unit&=~(whole//((1<<q)-1))
        U=unit.bit_count();v=L
        for q in factors:v=v//q*(q-1)
        assert U==v
        for p in pp:
            P=len(F[p]);mult=whole//((1<<P)-1)
            rr={a:[0,0] for a,d in opts[p]}
            for u in range(P):
                for mi,m in enumerate(ms):
                    a=rows_cache[p][mi][u]
                    if a in rr:rr[a][mi]|=1<<u
            masks[p]={a:tuple((v*mult)&unit for v in x) for a,x in rr.items()}
    else:
        Ulist=[u for u in range(1,min(L,500)) if gcd(u,L)==1];U=len(Ulist);unit=(1<<U)-1
        # Fast doubling independent from stored cycle values; cache by residues in each period.
        for p in pp:
            P=len(F[p]);rr={a:[0,0] for a,d in opts[p]};rows=rows_cache[p]
            for z,u in enumerate(Ulist):
                for mi in range(2):
                    a=rows[mi][u%P]
                    if a in rr:rr[a][mi]|=1<<z
            masks[p]=rr
    for p in pp:possible[p]=tuple(reduce(int.__or__,(v[mi] for v in masks[p].values()),0) for mi in range(2))
    # Order by decreasing possible density to shrink the search tree.
    pp.sort(key=lambda p:(-sum(v.bit_count() for v in possible[p]),len(opts[p]),p))
    zero=(0,0,0,0);empty=(zero,zero);suffix=[None]*(len(pp)+1);suffix[-1]=empty
    for i in range(len(pp)-1,-1,-1):suffix[i]=tuple(inc(v,w) for v,w in zip(suffix[i+1],possible[pp[i]]))
    def walk(i,debt,v):
        visited[j]+=1;n=0
        for weight,a,c in zip(ww,v,suffix[i]):
            v0,v1,v2,v3=add(a,c);low=unit&~(v2|v3)
            n+=weight*(3*(low&~v0&~v1).bit_count()+2*(low&v0&~v1).bit_count()+(low&~v0&v1).bit_count())
        if n*120>j*7*5*U:
            pruned[j]+=1;return
        assert i<len(pp),(pp,j)
        p=pp[i]
        for a,d in opts[p]:
            if debt+d<=B:walk(i+1,debt+d,tuple(inc(x,w) for x,w in zip(v,masks[p][a])))
    walk(0,0,empty)
assert ns=={0:23522,1:730,2:7}
print(json.dumps(dict(prime_sets=dict(ns),visited=dict(visited),pruned=dict(pruned)),indent=2))
