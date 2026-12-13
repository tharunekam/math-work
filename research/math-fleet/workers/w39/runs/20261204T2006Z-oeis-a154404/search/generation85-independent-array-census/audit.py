import math, json, numpy as np
ns=[50024839378823,50024943603545]
R=math.isqrt(max(ns)); b=np.ones(R+1,dtype=np.bool_); b[:2]=False
for p in range(2,math.isqrt(R)+1):
    if b[p]: b[p*p::p]=False
ps=np.flatnonzero(b)
results=[]
for n in ns:
    f=[0,1]; t=1; c=[]
    while f[-1]<=n: f.append(f[-1]+f[-2])
    while (z:=math.comb(2*t,t)//(t+1))<=n: c.append(z); t+=1
    witnesses=[]; pairs=tests=0
    for s in range(2,len(f)):
        for t,C in enumerate(c,1):
            p=n-f[s]-C
            if p<3: continue
            pairs+=1
            if p%2==0: continue
            divisors=ps[:np.searchsorted(ps,math.isqrt(p),side='right')]
            # Vector trial division across all primes through the square root.
            tests+=len(divisors)
            if not np.any(p%divisors==0): witnesses.append([s,t,p])
    results.append(dict(n=n,pairs=pairs,trial_divisions=tests,witnesses=witnesses))
print(json.dumps(results,separators=(',',':')))
