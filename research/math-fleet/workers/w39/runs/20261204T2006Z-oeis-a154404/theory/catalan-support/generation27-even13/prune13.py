"""Exact compressed high-mean case certificate for 13 nonzero wheel primes (even R)."""
from verify27 import F,data
from math import gcd,lcm
from collections import Counter
from functools import reduce
from sympy import factorint
import json

def audit(ms=(1,2),ww=(1,4),k=13):
    ds,D,td,tail,mins=data(ms,ww,k)
    prefix=[0]
    for w,p,ws in ds:prefix.append(prefix[-1]+w)
    def upper(i,j):
        end=min(i+j,len(ds));return prefix[end]-prefix[i]+(j-end+i)*td
    def sets(i,chosen,total):
        j=k-len(chosen)
        if total+upper(i,j)<3*D:return
        if total+j*td>=3*D:yield chosen,j,total
        if j==0:return
        for t in range(i,len(ds)):
            w,p,ws=ds[t]
            if total+w+upper(t+1,j-1)<3*D:break
            yield from sets(t+1,chosen+[ds[t]],total+w)
    ns=Counter();visited=Counter();pruned=Counter();maxT=Counter()
    def update(st,hit,allbits):
        return tuple((x&(~b&allbits),(y&(~b&allbits))|(x&b),(z&(~b&allbits))|(y&b)) for (x,y,z),b in zip(st,hit))
    def merge(st,su):
        return tuple((x&a,(x&b)|(y&a),(x&c)|(y&b)|(z&a)) for (x,y,z),(a,b,c) in zip(st,su))
    for chosen,j,total in sets(0,[],0):
        ns[j]+=1;P=[p for w,p,ws in chosen];T=lcm(6,*(len(F[p]) for p in P));maxT[j]=max(maxT[j],T)
        budget=total+j*td-3*D
        opts=[[(a,w-x) for x,a in ws if w-x<=budget] for w,p,ws in chosen]
        masks=[];poss=[]
        if j==0:
            us=[u for u in range(1,min(T,500)) if gcd(u,T)==1];U=len(us);allbits=(1<<U)-1
            for p,os in zip(P,opts):
                d={a:[0]*len(ms) for a,x in os}
                for i,u in enumerate(us):
                    for mi,m in enumerate(ms):
                        v=F[p][m*u%len(F[p])]
                        if v in d:d[v][mi]|=1<<i
                masks.append(d)
                poss.append(tuple(reduce(int.__or__,(v[mi] for v in d.values()),0) for mi in range(len(ms))))
        else:
            # Repeat the short masks to the full joint period, with no omitted units.
            def repeat(x,P):
                assert T%P==0
                n=T//P;z=0;offset=0;span=P
                while n:
                    if n&1:z|=x<<offset;offset+=span
                    n>>=1
                    if n:x|=x<<span;span*=2
                assert offset==T
                return z
            allbits=(1<<T)-1
            fac={int(q):int(e) for q,e in factorint(T).items()}
            # T is an lcm of periods <=180 and 6, so its factors are small.
            from math import prod,isqrt
            assert prod(q**e for q,e in fac.items())==T
            assert all(2<=q<=180 and all(q%d for d in range(2,isqrt(q)+1)) and e>0 for q,e in fac.items())
            for ell in fac:allbits &= ~repeat(1,ell)
            U=allbits.bit_count()
            assert U==prod(q**(e-1)*(q-1) for q,e in fac.items())
            for p,os in zip(P,opts):
                d={a:[0]*len(ms) for a,x in os};period=len(F[p])
                for u in range(period):
                    for mi,m in enumerate(ms):
                        v=F[p][m*u%period]
                        if v in d:d[v][mi]|=1<<u
                d={a:tuple(repeat(v,period)&allbits for v in vs) for a,vs in d.items()}
                masks.append(d)
                poss.append(tuple(reduce(int.__or__,(v[mi] for v in d.values()),0) for mi in range(len(ms))))
        # Future union masks can overcount but cannot omit an actual hit.
        order=sorted(range(len(P)),key=lambda i:(sum(v.bit_count() for v in poss[i]),-len(opts[i])),reverse=True)
        P=[P[i] for i in order];opts=[opts[i] for i in order];masks=[masks[i] for i in order];poss=[poss[i] for i in order]
        empty=tuple((allbits,allbits,allbits) for m in ms);suffix=[None]*(len(P)+1);suffix[-1]=empty
        for i in range(len(P)-1,-1,-1):suffix[i]=update(suffix[i+1],poss[i],allbits)
        def walk(i,debt,st,aa):
            visited[j]+=1
            bound=merge(st,suffix[i])
            # On every sampled row, bound counts actual prefix hits plus worst-case future hits.
            # For j=0 any row with <=2 certifies every descendant.
            # For j>0 the full unit sample certifies a deficit lower bound for every descendant.
            num=sum(w*sum(v.bit_count() for v in st) for w,st in zip(ww,bound))
            if num*tail.denominator>j*tail.numerator*sum(ww)*U:
                pruned[j]+=1;return
            assert i<len(P),(P,aa,j)
            for a,d in opts[i]:
                if debt+d<=budget:walk(i+1,debt+d,update(st,masks[i][a],allbits),aa+[a])
        walk(0,0,empty,[])
    assert ns=={0:23522,1:730,2:7}
    return dict(k=k,prime_sets=dict(ns),visited=dict(visited),pruned=dict(pruned),max_period=dict(maxT),bad=[])
if __name__=='__main__':print(json.dumps(audit(),indent=2))
