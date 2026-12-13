import math
from collections import Counter
N=[50014322322229,50014327048979]
limit=math.isqrt(max(N)); sieve=bytearray(b'\x01')*(limit+1); sieve[:2]=b'\x00\x00'
for p in range(2,math.isqrt(limit)+1):
    if sieve[p]: sieve[p*p::p]=b'\x00'*((limit-p*p)//p+1)
primes=[p for p in range(2,limit+1) if sieve[p]]
for n in N:
    fib=[]; s,a,b=0,0,1
    while a<=n-3:
        if s>=2: fib.append((s,a))
        s,a,b=s+1,b,a+b
    cat=[]; t=1
    while (c:=math.comb(2*t,t)//(t+1))<=n-3:
        cat.append((t,c));t+=1
    shifts={}
    for s,f in fib:
        for t,c in cat:
            if f+c<=n-3: shifts.setdefault(n-f-c,[]).append((s,t))
    witnesses=[]; divisions=0
    for p,pairs in sorted(shifts.items()):
        if p%2==0: continue
        prime=True
        for q in primes:
            if q*q>p: break
            divisions+=1
            if p%q==0: prime=False; break
        if prime: witnesses.extend((s,t,p) for s,t in pairs)
    assert len(witnesses)==len({w[2] for w in witnesses})=={50014322322229:14,50014327048979:11}[n]
    print(n,'indexed',len(witnesses),'distinct',len({w[2] for w in witnesses}),'eligible',sum(map(len,shifts.values())),'divisions',divisions)
    print(witnesses)
