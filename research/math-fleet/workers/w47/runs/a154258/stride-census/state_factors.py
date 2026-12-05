"""Exactly characterize primes causing a repeated-state obstruction in a short stride."""
from itertools import product
from math import gcd, isqrt
import json


def fib_pair(n):
    a,b=0,1
    for _ in range(n): a,b=b,a+b
    return a,b


def prime_factors(n):
    ans=[];p=2
    while p*p <= n:
        if n%p==0:
            ans.append(p)
            while n%p==0:n//=p
        p=3 if p==2 else p+2
    if n>1:ans.append(n)
    return ans


def inspect(D):
    rows=[]
    for j in range(1,5):
        x,y=fib_pair(j*D);g=gcd(x,y-1)
        rows.append(dict(j=j,index=j*D,state_gcd=g,prime_factors=prime_factors(g)))
    primes=sorted({q for r in rows for q in r['prime_factors']})
    return dict(stride=D,rows=rows,possible_primes=primes)


def small_replay():
    checked=0
    for q in range(3,150):
        if any(q%k==0 for k in range(2,isqrt(q)+1)):continue
        v=[];x,y=0,1
        while not v or (x,y)!=(0,1):
            v.append(x);x,y=y,(x+y)%q
        for D in (6,12,24,48):
            listed=q in inspect(D)['possible_primes']
            for s in range(len(v)):
                states=[(v[(s+j*D)%len(v)],v[(s+j*D+1)%len(v)]) for j in range(5)]
                assert (len(set(states))<5)==listed
                if not listed:
                    values=[pair[0] for pair in states]
                    assert max(values.count(x) for x in values)<=2
                checked+=1
    return checked

if __name__=='__main__':
    print(json.dumps({'strides':[inspect(D) for D in (6,12,24,48)],
                      'independent_state_grids_below_150':small_replay()},indent=2))
