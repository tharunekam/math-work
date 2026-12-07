"""Count composite residuals by their least prime factor, using only integer comparisons."""
from bisect import bisect_right
from fractions import Fraction
from math import isqrt
import argparse
import json

def shifts(limit):
    fib=[0,1]
    while fib[-1] <= limit:
        fib.append(fib[-2]+fib[-1])
    return sorted({a+b*b for s,a in enumerate(fib[2:],2) for t,b in enumerate(fib[2:],2)
                   if a+b*b<=limit and (s%3 or t%3)})

def smallest_factors(limit):
    spf=list(range(limit+1))
    for p in range(2,isqrt(limit)+1):
        if spf[p]==p:
            for r in range(p*p,limit+1,p):
                if spf[r]==r: spf[r]=p
    return spf

def brute(limit,ratio):
    a,b=ratio.numerator,ratio.denominator
    hs=shifts(limit)
    spf=smallest_factors(limit)
    tally=[0,0]
    for n in range(5,limit+1):
        for h in hs:
            r=n-h
            if r<3: break
            if r%2 and spf[r]<r and (b*spf[r])**2>=a*a*n:
                tally[n%2]+=1
    return tally

def pairs(limit,ratio):
    a,b=ratio.numerator,ratio.denominator
    hs=shifts(limit)
    # At least p*q <= limit and q <= (b/a)^2 p, so q^2 <= limit*(b/a)^2.
    max_q=isqrt(limit*b*b)//a
    spf=smallest_factors(max_q)
    primes=[n for n in range(3,max_q+1,2) if spf[n]==n]
    pi=[0]*(max_q+1)
    for q in primes: pi[q]=1
    for q in range(1,max_q+1): pi[q]+=pi[q-1]
    semi=[0,0]
    for i,p in enumerate(primes):
        if p*p+2>limit: break
        cap=min(limit,b*b*p*p//(a*a))
        for h in hs:
            if h+p*p>cap: break
            qmax=(cap-h)//p
            semi[1-h%2]+=pi[qmax]-i
    # A surviving integer with >=3 factors has n<(b/a)^6.
    small=min(limit,b**6//a**6)
    extra=[0,0]
    if small>=5:
        spf=smallest_factors(small)
        for r in range(3,small+1,2):
            p=spf[r]
            co=r//p
            if co==1 or spf[co]==co: continue
            cap=min(limit,b*b*p*p//(a*a))
            for h in hs:
                if r+h>cap: break
                extra[(r+h)%2]+=1
    return {"limit":limit,"c":str(ratio),"semiprimes":semi,"higher_factors":extra,
            "incidences":[x+y for x,y in zip(semi,extra)]}

if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--limits",nargs="+",type=int,default=[1000,10000,100000])
    ap.add_argument("--ratios",nargs="+",type=Fraction,default=[Fraction(1,2),Fraction(3,4),Fraction(9,10),Fraction(99,100)])
    ap.add_argument("--direct-through",type=int,default=10000)
    args=ap.parse_args()
    for limit in args.limits:
        for c in args.ratios:
            assert limit>=5 and 0<c<=1
            row=pairs(limit,c)
            if limit<=args.direct_through:
                assert brute(limit,c)==row["incidences"]
                row["direct_verified"]=True
            print(json.dumps(row,separators=(",",":")),flush=True)
