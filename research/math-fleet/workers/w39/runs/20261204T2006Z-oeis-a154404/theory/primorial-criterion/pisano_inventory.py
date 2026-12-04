"""Measure the actual small-order supply for the proposed shared randomness criterion."""
import json
import math
from pathlib import Path


def mat_fib(n,p):
    a,b=0,1
    for bit in bin(n)[2:]:
        c=a*((2*b-a)%p)%p
        d=(a*a+b*b)%p
        a,b=(d,(c+d)%p) if bit=='1' else (c,d)
    return a,b


def factors(n,spf):
    result=[]
    while n>1:
        q=spf[n];result.append(q)
        while n%q==0:n//=q
    return result


def exact_period(p,spf):
    if p in (2,5):return 3 if p==2 else 20
    m=p-1 if p%5 in (1,4) else 2*(p+1)
    assert mat_fib(m,p)==(0,1)
    for q in factors(m,spf):
        while m%q==0 and mat_fib(m//q,p)==(0,1):m//=q
    assert all(mat_fib(m//q,p)!=(0,1) for q in factors(m,spf))
    return m


def calculate(old):
    cutoff=10**6
    bound=2*cutoff+3
    spf=list(range(bound+1))
    for p in range(2,math.isqrt(bound)+1):
        if spf[p]==p:
            for j in range(p*p,bound+1,p):
                if spf[j]==j:spf[j]=p
    primes=[p for p in range(3,cutoff,2) if spf[p]==p]
    items=[];rows=[];endpoints=[10**j for j in range(2,7)]
    for end in endpoints:
        start=items[-1][0] if items else 2
        for p in primes:
            if p<=start:continue
            if p>end:break
            items.append((p,exact_period(p,spf)))
        available=[(q,j) for q,j in items if q not in old]
        # Thresholds restrict the inventory to primes with a large index relative to q.
        exposure={}
        for h in (0,4,16,64,256):
            sub=[(q,j) for q,j in available if q>=h*j]
            exposure[str(h)]={'number':len(sub),'sum_reciprocal_prime':sum(1/q for q,_ in sub),
                              'sum_reciprocal_Pisano':sum(1/j for _,j in sub)}
        rows.append({'x':end,'fresh_supply':exposure})
    return rows


if __name__=='__main__':
    root=Path(__file__).resolve().parent
    old={int(k) for k in json.loads((root/'joint-primes.json').read_text())}
    data=calculate(old)
    (root/'pisano-inventory.json').write_text(json.dumps(data,indent=2)+'\n')
    for row in data:print(row['x'],row['fresh_supply']['0'],row['fresh_supply']['16'])
