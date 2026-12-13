import math
import sys
n=int(sys.argv[1]); fs=[]; a,b=0,1; s=0
while a<=n-3:
    if s>=2: fs.append((s,a))
    a,b=b,a+b; s+=1
cs=[]; t=1
while (c:=math.comb(2*t,t)//(t+1))<=n-3:
    cs.append((t,c)); t+=1
lim=math.isqrt(n); sieve=bytearray(b'\1')*(lim+1); sieve[:2]=b'\0\0'
for p in range(2,math.isqrt(lim)+1):
    if sieve[p]: sieve[p*p::p]=b'\0'*((lim-p*p)//p+1)
ps=[p for p in range(2,lim+1) if sieve[p]]
cache={}; witnesses=[]; divisions=0; pairs=0
for s,f in fs:
    for t,c in cs:
        p=n-f-c
        if p<3: continue
        pairs+=1
        if p not in cache:
            prime=p%2==1
            if prime:
                for q in ps:
                    if q*q>p: break
                    divisions+=1
                    if p%q==0:
                        prime=False; break
            cache[p]=prime
        if cache[p]: witnesses.append((s,t,p))
print('n',n,'eligible_pairs',pairs,'distinct_residuals',len(cache),'base_primes',len(ps),'trial_divisions',divisions,'distinct_prime_summands',len(set(p for _,_,p in witnesses)),'indexed_triples',len(witnesses))
for row in witnesses: print(*row)
