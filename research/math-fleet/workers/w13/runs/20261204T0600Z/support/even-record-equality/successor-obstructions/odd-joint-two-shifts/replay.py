from collections import defaultdict
from math import gcd, isqrt, prod
from fractions import Fraction
import json
W=360360; L=2*W; S={1,2,3,4,5,6,8,9,10,12,18,20,24}
def prime(n):
    return n>=2 and all(n%i for i in range(2,isqrt(n)+1))
P=[k+1 for k in range(14,L+1) if L%k==0 and prime(k+1)]
assert len(P)==75 and max(P)==180181
# p=17 is included, divisor 16; no omitted p>13 (p=17 is first).
for p in P:
    for x in (15,16,17,18):
        if x%p:
            assert (x-1)%p not in {j%p for j in S} and (x-2)%p not in {j%p for j in S}

def classify(p,d):
    s={j%p for j in S}; c=[0]*5 # neutral, mandatory, double, A14, A16
    for a in range(1,p):
        x=pow(a,d,p)
        f0=(x-1)%p in s; f1=(x-2)%p in s
        if f0 and f1: k=2
        elif f0: k=1
        elif x==15%p: k=3
        elif x==17%p: k=4
        else: k=0
        c[k]+=1
    return c
N=prod(p-1 for p in P)
rows=[]
for d in range(1,17):
    old=[1]+[0]*d
    dp={(0,0,0):1}
    for p in P:
        neutral,must,dead,a,b=classify(p,d)
        old=[v*(neutral+a+b)+(old[i-1]*must if i else 0) for i,v in enumerate(old)]
        nxt=defaultdict(int)
        for (m,u,v),count in dp.items():
            for dm,du,dv,w in [(0,0,0,neutral),(1,0,0,must),(0,1,0,a),(0,0,1,b)]:
                m2,u2,v2=m+dm,u+du,v+dv
                if w and m2+max(0,u2-1)+max(0,v2-1)<=d:
                    nxt[m2,u2,v2]+=count*w
        dp=nxt
    oldn=sum(old); newn=sum(dp.values()); assert newn<=oldn
    rows.append({'d':d,'single_survivors':str(oldn),'joint_survivors':str(newn),'additional_excluded':str(oldn-newn)})
# Explicit class: 3 optional absent collisions, all other primes T=1.
assert all(15%p not in (0,) for p in (17,19,23))
from sympy.ntheory.modular import crt
from sympy import isprime
base,mod=map(int,crt([L,17,19,23],[1,15,15,15]))
for t in range(1000000):
    ell=base+t*mod
    if not isprime(ell): continue
    f0=f1=False; mandatory=[]; dead=[]
    for p in P:
        x=ell%p; s={j%p for j in S}
        f0=(x-1)%p in s; f1=(x-2)%p in s
        if f0 and f1: dead.append(p)
        elif f0: mandatory.append(p)
    if not dead and len(mandatory)<=1: break
else: raise RuntimeError('no seed')
assert prime(ell)
print(json.dumps({'prime_count':len(P),'total':str(N),'rows':rows,'seed':{'ell':ell,'trial_division_through':isqrt(ell),'mandatory':mandatory,'A14':[p for p in P if ell%p==15%p],'A16':[p for p in P if ell%p==17%p]}},separators=(',',':')))
