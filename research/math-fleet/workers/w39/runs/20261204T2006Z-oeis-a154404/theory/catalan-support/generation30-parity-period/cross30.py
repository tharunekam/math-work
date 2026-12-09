"""Independent arithmetic replay of the selective-period certificate.
Shares the original short-period inventory and exact Lucas primality routine only.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"generation27-correlation-wheel"))
from verify27 import F,certify
from fractions import Fraction as Q
from math import gcd,prod,isqrt
from collections import Counter
import json

def pair(n,p=None):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*(2*b-a);d=a*a+b*b
        a,b=(d,c+d) if bit=='1' else (c,d)
        if p:a%=p;b%=p
    return a,b

x=json.load(open('longperiod30.json'));N=x['N'];assert N==100000
# Compute totients via the divisor-sum identity, not the prime sieve.
phi=list(range(N+1))
for i in range(1,N+1):
    for j in range(2*i,N+1,i):phi[j]-=phi[i]
periods={p:len(v) for p,v in F.items()}
for P,fac in x['period_factorizations'].items():
    P=int(P);a,b=pair(P);assert prod(int(p)**e for p,e in fac.items())==gcd(a,b-1)
    for p,e in fac.items():
        p=int(p);certify(p)
        if p==2:continue
        if p not in periods:
            periods[p]=next(d for d in range(1,P+1) if P%d==0 and pair(d,p)==(0,1))
        assert P%periods[p]==0
assert sum(P<=180 for P in periods.values())==123
assert sum(P>180 for P in periods.values())==x['extra_primes']
for case in x['cases']:
    m,n=case['multipliers'];w,z=case['weights'];B=Q(case['tail'])
    assert sum(Q(2*a,(w+z)*isqrt(N//(2*b))) for a,b in ((w,m),(z,n)))<B
    selected=[]
    for P in range(182,N+1,2):
        q=P//gcd(P,m);r=P//gcd(P,n)
        if Q(2*w,phi[q])+Q(z*(1+(r%4==0)),phi[r])>B*(w+z):selected.append(P)
    assert selected==case['exception_periods'] and all(str(P) in x['period_factorizations'] for P in selected)
    short=[];heavy=[];count=0
    for p,P in periods.items():
        if P>180 and P not in selected:continue
        c=Counter()
        for a,b in ((m,w),(n,z)):
            for i in range(P):
                if gcd(i,P)==1:c[pair(a*i,p)[0]]+=b
        assert not c[0]
        v=Q(max(c.values()),sum(c.values()))
        if P<=180:short.append(v)
        else:
            count+=1
            if v>B:heavy.append((v,p))
    heavy.sort();short.sort(reverse=True);E=sum((v-B for v,p in heavy),Q(0))
    assert count==case['actual_large_prime_count'] and E==Q(case['excess'])
    assert heavy==sorted((Q(r['maximum']),int(r['p'])) for r in case['heavy'])
    assert short[:10]==list(map(Q,case['small_maxima']))
    for s,k in enumerate(case['max_large_by_small']):
        S=sum(short[:s])+E
        assert k==-1 and S>=3 or k>=0 and S+k*B<3<=S+(k+1)*B
print(json.dumps(dict(cases=len(x['cases']),exception_periods=len(x['period_factorizations']),prime_periods=len(periods),status='PASS'),sort_keys=True))
