import math,sys
from collections import Counter
n=int(sys.argv[1]); F=[0,1]
while F[-1]<n: F.append(sum(F[-2:]))
C=[];t=1
while (c:=math.comb(2*t,t)//(t+1))<n: C.append((t,c));t+=1
pairs=[(s,t,n-f-c) for s,f in enumerate(F) if s>=2 for t,c in C if n-f-c>=3]
limit=math.isqrt(n); sieve=bytearray(b'\x01')*(limit+1); sieve[:2]=b'\0\0'
for p in range(2,math.isqrt(limit)+1):
 if sieve[p]: sieve[p*p::p]=b'\0'*((limit-p*p)//p+1)
primes=[p for p in range(2,limit+1) if sieve[p]]; table={}; divisions=0
for v in sorted({p for _,_,p in pairs}):
 if v%2==0:table[v]=False;continue
 table[v]=True
 for q in primes:
  if q*q>v:break
  divisions+=1
  if v%q==0:table[v]=False;break
hits=[(s,t,p) for s,t,p in pairs if table[p]]
print('n',n,'eligible_pairs',len(pairs),'distinct_residuals',len(table),'base_primes',len(primes),'trial_divisions',divisions,'distinct_prime_summands',len(set(p for _,_,p in hits)),'indexed_triples',len(hits))
for h in hits:print(*h)
assert len(hits)==11 and len({p for _,_,p in hits})==11
