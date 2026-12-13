# Independent classification audit using exact integer identities and SymPy's
# deterministic < 2**64 primality test; original C++ proof uses trial division.
from pathlib import Path
from math import comb
from collections import defaultdict
from sympy import isprime
ns=list(map(int,Path('low-prefix-targets.txt').read_text().split()))
rows=defaultdict(dict); sums={}; checks=0
for line in Path('exact-pairs.txt').read_text().splitlines():
    kind,*rest=line.split(); n,*r=map(int,rest)
    if kind=='summary':
        assert n not in sums; sums[n]=r; continue
    s,t,p,*fac=r
    assert (s,t) not in rows[n]
    rows[n][s,t]=(kind,p,fac)
assert set(rows)==set(ns)==set(sums)
for n in ns:
    f=[0,1]
    while f[-1]<=n: f.append(f[-2]+f[-1])
    c=[1]; t=1
    while c[-1]<=n:
        c.append(comb(2*t,t)//(t+1)); t+=1
    expected={(s,t):n-f[s]-c[t] for s in range(2,len(f)) for t in range(1,len(c)) if f[s]+c[t]+3<=n}
    assert set(rows[n])==set(expected)
    prime=[]
    for (s,t),(kind,p,fac) in rows[n].items():
        assert expected[s,t]==p and s<=n+1 and t<=n
        if kind=='prime':
            assert not fac and p%2 and isprime(p); prime.append(p)
        else:
            assert kind=='factor' and len(fac)==1 and 1<fac[0]<p and p%fac[0]==0
        checks+=1
    assert sums[n][:3]==[len(expected),len(prime),len(set(prime))]
print(f'targets={len(ns)} pairs={checks} indexed_primes={sum(s[1] for s in sums.values())} trial_divisions={sum(s[3] for s in sums.values())} minimum_indexed={min(s[1] for s in sums.values())} minimum_distinct={min(s[2] for s in sums.values())}')
