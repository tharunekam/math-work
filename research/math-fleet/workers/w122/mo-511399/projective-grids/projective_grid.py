"""Enumerate all integral positive two-row, three-column matrices with prescribed bilinear cross ratios."""
from collections import defaultdict, Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from pathlib import Path
import json, sys
from sympy import factorint


def fractional(n, d):
    g = gcd(n,d)
    return n//g,d//g


@lru_cache(10000)
def factors(n):
    a={int(p):int(e)for p,e in factorint(n).items()}
    assert prod(p**e for p,e in a.items())==n
    return a


def all_divisors(fs):
    values=[1]
    for p,e in fs.items():
        old=values.copy()
        for i in range(1,e+1):
            power=p**i
            values.extend(q*power for q in old)
    return values


def grids(M,N,maximum,divisor_limit):
    delta=M-N
    maxproduct=(N-1)//delta
    if maxproduct<1:
        return maxproduct,0,0,[]
    fs=dict(factors(N))
    for p,e in factors(delta).items():fs[p]=fs.get(p,0)+e
    models=[];products=grids=deferred=0
    for ax in range(1,min(maximum,maxproduct)+1):
        K=N-delta*ax
        merged=fs.copy()
        for p,e in factors(1+ax).items():merged[p]=merged.get(p,0)+2*e
        count=prod(e+1 for e in merged.values())
        if count>divisor_limit:
            deferred+=1
            continue
        products+=1
        total=N*delta*(1+ax)**2
        candidates=defaultdict(list)
        for a in all_divisors(factors(ax)):
            x=ax//a
            candidates[-M*a%K].append((a,x))
        for u in all_divisors(merged):
            for a,x in candidates.get(u%K,()):
                b=(u+M*a)//K
                y,rem=divmod(total//u+M*x,K)
                if rem or b<=a or y<=x:continue
                assert N*(1+a*x)*(1+b*y)==M*(1+b*x)*(1+a*y)
                grids+=1
                models.append((a,b,x,y))
    return maxproduct,products,deferred,models


def solve(source,maximum,divisor_limit):
    shape=defaultdict(set)
    for abc,marks in source:
        for i,j,k in combinations(sorted(marks),3):
            for u,v in combinations(sorted(abc),2):
                R=Fraction((1+i*u)*(1+k*v),(1+i*v)*(1+k*u))
                S=Fraction((1+i*u)*(1+j*v),(1+i*v)*(1+j*u))
                assert 1<S<R
                shape[R].update((S,R/S))
    for R,interiors in sorted(shape.items(),key=lambda s:(s[0].denominator//(s[0].numerator-s[0].denominator),s[0])):
        M,N=R.numerator,R.denominator
        cutoff,products,deferred,rows=grids(M,N,maximum,divisor_limit)
        targets=defaultdict(set);mappings=0
        for a,b,x,y in rows:
            for S in interiors:
                s0,s1=S.numerator,S.denominator
                top=s0*(1+a*y)-s1*(1+a*x)
                bottom=s1*y*(1+a*x)-s0*x*(1+a*y)
                if bottom<=0:continue
                c,rem=divmod(top,bottom)
                if rem or not a<c<b:continue
                mappings+=1
                first=(1+a*x)*(1+b*x)*(1+c*x);last=(1+a*y)*(1+b*y)*(1+c*y)
                if isqrt(first)**2!=first or isqrt(last)**2!=last:continue
                scale=gcd(gcd(a,b),c)
                targets[a//scale,c//scale,b//scale].update((x*scale,y*scale))
        yield [M,N,len(interiors),cutoff,products,deferred,len(rows),mappings,[[a,sorted(h)]for a,h in targets.items()]]


if __name__=='__main__':
    source=json.loads(Path(sys.argv[1]).read_text())
    for r in solve(source,int(sys.argv[2]),int(sys.argv[3])):
        print(json.dumps(r,separators=(',',':')),flush=True)
