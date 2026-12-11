# Independently enumerate every registered indexed pair for the two census minimizers.
from math import comb,isqrt
from collections import Counter
N=[50014264142617,50014264227787]
limit=isqrt(max(N)); sieve=bytearray(b'\1')*(limit+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(limit)+1):
    if sieve[p]:sieve[p*p::p]=b'\0'*((limit-p*p)//p+1)
primes=[i for i,b in enumerate(sieve) if b]
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)
checks=0
for n in N:
    witnesses=[];s=2;cache={};pairs=0
    while fib(s)[0]+1+3<=n:
        t=1
        while (p:=n-fib(s)[0]-comb(2*t,t)//(t+1))>=3:
            pairs+=1
            if p not in cache:
                v=p%2==1
                if v:
                    for d in primes:
                        if d*d>p:break
                        checks+=1
                        if p%d==0:v=False;break
                cache[p]=v
            if cache[p]:witnesses.append((s,t,p))
            t+=1
        s+=1
    assert len(witnesses)==len({p for _,_,p in witnesses})==15
    print(n,'pairs',pairs,'distinct_residuals',len(cache),'witnesses',witnesses)
print('trial_divisions',checks)
