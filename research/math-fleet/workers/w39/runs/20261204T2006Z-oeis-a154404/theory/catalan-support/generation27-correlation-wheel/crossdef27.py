"""Independent prime-set/deficit check for the 10-coordinate odd wheel.
Uses the certified inventory in verify27.py, but separate fast doubling and bit arithmetic."""
from verify27 import F
from collections import Counter
from fractions import Fraction as Q
from math import gcd,lcm
import json

def fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a)%p;d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a

ms=(3,6);k=10;tail=Q(2,15)
tables={}
for p,v in F.items():
    P=len(v);us=[u for u in range(P) if gcd(u,P)==1]
    c=Counter(fib(m*u,p) for m in ms for u in us)
    d={a:Q(n,2*len(us)) for a,n in c.items() if Q(n,2*len(us))>tail}
    assert c[0]==0
    if d:tables[p]=d
maxima={p:max(d.values()) for p,d in tables.items()};pseq=sorted(tables)
D=lcm(tail.denominator,*(v.denominator for d in tables.values() for v in d.values()))
num={p:{a:int(x*D) for a,x in d.items()} for p,d in tables.items()};mx={p:int(x*D) for p,x in maxima.items()};b=int(tail*D)
ns=Counter();nc=Counter();minmargin={}

def subsets(i,pp,mass):
    j=k-len(pp)
    if mass+j*b>=3*D:yield pp,j,mass
    if not j or i==len(pseq):return
    ub=sorted((mx[p] for p in pseq[i:]),reverse=True)[:j]
    if mass+sum(ub)+(j-len(ub))*b<3*D:return
    p=pseq[i]
    yield from subsets(i+1,pp+[p],mass+mx[p])
    # Unlike the primary set search, only emit a subset at its last included
    # prime; avoid repeated emission on the exclusion branch.
    yield from exclude(i+1,pp,mass)
def exclude(i,pp,mass):
    j=k-len(pp)
    if not j or i==len(pseq):return
    ub=sorted((mx[p] for p in pseq[i:]),reverse=True)[:j]
    if mass+sum(ub)+(j-len(ub))*b<3*D:return
    p=pseq[i]
    yield from subsets(i+1,pp+[p],mass+mx[p])
    yield from exclude(i+1,pp,mass)

for pp,j,mass in subsets(0,[],0):
    ns[j]+=1;L=lcm(6,*(len(F[p]) for p in pp));B=mass+j*b-3*D
    opts=[[(a,mx[p]-x) for a,x in num[p].items() if mx[p]-x<=B] for p in pp]
    U=[u for u in range(1,L if j else min(L,200)) if gcd(u,L)==1]
    # Build masks on the combined sample (m,u) rather than separate multipliers.
    N=2*len(U);allbits=(1<<N)-1;mask=[]
    for p,opt in zip(pp,opts):
        d={a:bytearray((N+7)//8) for a,c in opt}
        for i,u in enumerate(U):
            for mi,m in enumerate(reversed(ms)):
                a=fib(m*u%len(F[p]),p);z=2*i+mi
                if a in d:d[a][z//8]|=1<<(z%8)
        mask.append({a:int.from_bytes(v,'little') for a,v in d.items()})
    def walk(i,debt,v0,v1,v2,v3):
        if i==len(pp):
            nc[j]+=1
            # binary count bitplanes; there are at most 10 hits, hence four bits.
            low=allbits^(v2|v3)
            zero=low&~v0&~v1;one=low&v0&~v1;two=low&~v0&v1
            if not j:assert zero|one|two
            else:
                n=3*zero.bit_count()+2*one.bit_count()+two.bit_count()
                margin=Q(n,N)-j*tail
                assert margin>0
                if j not in minmargin or margin<minmargin[j]:minmargin[j]=margin
            return
        for a,d in opts[i]:
            if debt+d>B:continue
            w=mask[i][a];c0=v0&w;c1=v1&c0;c2=v2&c1
            walk(i+1,debt+d,v0^w,v1^c0,v2^c1,v3^c2)
    walk(0,0,0,0,0,0)
assert ns=={0:626,1:118,2:15}
assert nc=={0:682720,1:37664,2:1824}
assert minmargin=={1:Q(67,960),2:Q(11,240)}
print(json.dumps(dict(prime_sets=dict(ns),cases=dict(nc),min_margin={j:str(v) for j,v in minmargin.items()}),indent=2))
