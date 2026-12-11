# Independently enumerate all indexed shifts and use exact trial division.
from math import comb,isqrt
from sys import argv
n=int(argv[1]); expected=int(argv[2])
f=[];a,b=0,1;s=0
while a<=n-3:
    if s>=2:f.append((s,a))
    a,b=b,a+b;s+=1
c=[];t=1
while (v:=comb(2*t,t)//(t+1))<=n-3:
    c.append((t,v));t+=1
limit=isqrt(n);live=bytearray(b'\1')*(limit+1);live[0:2]=b'\0\0'
for p in range(2,isqrt(limit)+1):
    if live[p]:live[p*p::p]=b'\0'*((limit-p*p)//p+1)
primes=[p for p in range(2,limit+1) if live[p]]
cache={};witness=[];checks=0;eligible=0
for s,fv in f:
    for t,cv in c:
        q=n-fv-cv
        if q<3:continue
        eligible+=1
        if q not in cache:
            ok=q%2==1
            if ok:
                for p in primes:
                    if p*p>q:break
                    checks+=1
                    if q%p==0:ok=False;break
            cache[q]=ok
        if cache[q]:witness.append((s,t,q))
assert len(witness)==len({q for s,t,q in witness})==expected
print('n',n,'fib',len(f),'cat',len(c),'eligible',eligible,'distinct_residuals',len(cache),'base_primes',len(primes),'trial_divisions',checks,'indexed',len(witness),'distinct_primes',len({q for s,t,q in witness}))
for v in witness:print(*v)
