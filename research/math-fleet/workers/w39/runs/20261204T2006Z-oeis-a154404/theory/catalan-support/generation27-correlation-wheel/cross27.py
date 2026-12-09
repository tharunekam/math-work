"""Independent enumeration of high-mean prime sets and residues.
Shares only certified inventory and tail minima with verify27.py."""
from verify27 import F, phi
from collections import Counter
from fractions import Fraction as Q
from math import gcd,lcm
from itertools import product
import json

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a

def audit(ms,ww,k,tail,expected):
    # Counts based on independent fast doubling, not stored cycle values.
    tables={}
    for p,v in F.items():
        P=len(v);us=[u for u in range(P) if gcd(u,P)==1];c=Counter()
        for u in us:
            for m,w in zip(ms,ww):c[fib(m*u,p)]+=w
        assert c[0]==0 and len(us)==phi[P]
        d={a:Q(x,sum(ww)*len(us)) for a,x in c.items() if Q(x,sum(ww)*len(us))>tail}
        if d:tables[p]=d
    maxima={p:max(d.values()) for p,d in tables.items()}
    pseq=sorted(tables)
    top=sorted(maxima.values(),reverse=True)
    # Any unknown/padding coordinate forces mean strictly below 3.
    anon_bound=sum(top[:k-1],tail);assert anon_bound<3
    def sets(i,chosen,mass):
        need=k-len(chosen)
        if not need:
            if mass>=3:yield chosen,mass
            return
        if len(pseq)-i<need or mass+sum(sorted((maxima[p] for p in pseq[i:]),reverse=True)[:need])<3:return
        p=pseq[i]
        yield from sets(i+1,chosen+[p],mass+maxima[p])
        yield from sets(i+1,chosen,mass)
    nset=ncase=0;maxT=0
    for pp,mass in sets(0,[],Q(0)):
        nset+=1;T=lcm(6,*(len(F[p]) for p in pp));maxT=max(maxT,T)
        # Precompute a finite deterministic witness sample, independent of DFS ordering.
        # An exact fast-doubling Fibonacci row is accepted only when it proves <=2 hits.
        us=[u for u in range(1,min(T,200)) if gcd(u,T)==1]
        witness_rows=[tuple(fib(m*u,p) for p in pp) for u in us for m in reversed(ms)]
        opts=[[(a,maxima[p]-x) for a,x in tables[p].items() if mass-maxima[p]+x>=3] for p in pp]
        # Exact integer deficits allow Cartesian enumeration without rational addition in the loop.
        D=lcm(mass.denominator,*(d.denominator for opt in opts for a,d in opt));B=int((mass-3)*D)
        opti=[[(a,int(d*D)) for a,d in opt] for opt in opts]
        def residues(i,aa,debt):
            if i==k:yield tuple(aa);return
            for a,d in opti[i]:
                if debt+d<=B:yield from residues(i+1,aa+[a],debt+d)
        for aa in residues(0,[],0):
            ncase+=1
            assert any(sum(x==y for x,y in zip(row,aa))<=2 for row in witness_rows), (pp,aa)
    assert ncase==expected
    return dict(k=k,anonymous_upper=str(anon_bound),heavy_prime_sets=nset,heavy_cases=ncase,max_period=maxT)
print(json.dumps([audit((3,6),(1,1),9,Q(2,15),1536),audit((1,2),(1,4),12,Q(7,120),635904)],indent=2))
