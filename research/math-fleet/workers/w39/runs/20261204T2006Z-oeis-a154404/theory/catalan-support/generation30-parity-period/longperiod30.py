"""Exact selective-period inventory and tail bounds for nonzero-residue wheel primes.
Dependency: original generation-27 verify27.py (certified short-period inventory).
SymPy discovers factors; full product and recursive Lucas certificates are checked.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"generation27-correlation-wheel"))
from verify27 import F,certify,proved
from fractions import Fraction as Q
from math import gcd,prod,isqrt
from collections import Counter
from sympy import factorint
import json,time,sys
N=100000
phi=list(range(N+1))
for p in range(2,N+1):
    if phi[p]==p:
        for j in range(p,N+1,p):phi[j]-=phi[j]//p

def bound(P,m,w):
    q=P//gcd(P,m);r=q//2
    assert P//gcd(P,2*m)==r
    return (Q(2*w[0],phi[q])+Q((2 if r%4==0 else 1)*w[1],phi[r]))/sum(w)

def hits(p,v,m,w):
    P=len(v);c=Counter()
    for u in range(P):
        if gcd(u,P)==1:
            for mult,weight in zip((m,2*m),w):c[v[mult*u%P]]+=weight
    assert c[0]==0
    return Q(max(c.values()),sum(w)*phi[P])

SHORT=dict(F);extra={};faclog={}
# Include exact factor products for every exceptional period, not only the
# primes whose marginals turn out to exceed the chosen tail.
def add_period(P):
    if P in faclog:return
    a,b=0,1
    for _ in range(P):a,b=b,a+b
    g=gcd(a,b-1);fac={int(p):int(e) for p,e in factorint(g).items()}
    assert prod(p**e for p,e in fac.items())==g
    for p in fac:
        certify(p)
        if p in SHORT or p in extra or p==2:continue
        a,b=0,1;v=[]
        for _ in range(P):
            v.append(a);a,b=b,(a+b)%p
            if (a,b)==(0,1):break
        else:raise AssertionError(p)
        assert len(v)>180 and P%len(v)==0
        extra[p]=v
    faclog[P]={str(p):e for p,e in sorted(fac.items())}
    print('period',P,'gcd_bits',g.bit_length(),'factors',len(fac),'total_new',len(extra),file=sys.stderr,flush=True)

cases=[]
for m,w,thresholds in [(3,(1,1),(Q(1,8),Q(3,32),Q(1,12),Q(1,16),Q(1,20))), (1,(1,4),(Q(9,160),Q(1,20),Q(1,25),Q(1,30),Q(1,40)))]:
    small=sorted((hits(p,v,m,w) for p,v in SHORT.items()),reverse=True)
    for B in thresholds:
        assert sum((Q(2*wi,sum(w)*isqrt(N//(2*mi))) for mi,wi in zip((m,2*m),w)),Q(0))<B
        periods=[P for P in range(182,N+1,2) if bound(P,m,w)>B]
        for P in periods:add_period(P)
        # Filter by actual period; this works even when the shared inventory
        # contains primes from additional periods belonging to another case.
        candidates={p:hits(p,v,m,w) for p,v in extra.items() if len(v) in periods}
        heavy=sorted((x,p) for p,x in candidates.items() if x>B)
        E=sum((x-B for x,p in heavy),Q(0))
        table=[];s=Q(0)
        for ksmall in range(0,11):
            if ksmall:s+=small[ksmall-1]
            kmax=max(-1,(3-s-E)//B)
            while kmax>=0 and s+E+kmax*B>=3:kmax-=1
            table.append(int(kmax))
        cases.append(dict(multipliers=[m,2*m],weights=list(w),tail=str(B),exception_periods=periods,
                    actual_large_prime_count=len(candidates),heavy=[dict(p=str(p),period=len(extra[p]),maximum=str(x)) for x,p in heavy],
                    excess=str(E),max_large_by_small=table,small_maxima=[str(x) for x in small[:10]]))
        print('case',m,B,'excess',E,'max_large',table[0],file=sys.stderr,flush=True)
print(json.dumps(dict(short_primes=len(SHORT),extra_primes=len(extra),certified_primes=len(proved),N=N,period_factorizations=faclog,cases=cases),separators=(",",":")))
