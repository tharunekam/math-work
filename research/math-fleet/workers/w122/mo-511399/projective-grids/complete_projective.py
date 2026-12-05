"""Verify integral outer grids, using two smaller divisor lists for large products."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod
from fractions import Fraction
from pathlib import Path
import json,sys

@lru_cache(None)
def factor(n):
    fs={}
    p=2
    while p*p<=n:
        while n%p==0:
            fs[p]=fs.get(p,0)+1
            n//=p
        p+=1 if p==2 else 2
    if n>1:fs[n]=1
    return fs


def divisors(fs):
    ds=[1]
    for p,e in fs.items():
        old=ds.copy();t=1
        for _ in range(e):
            t*=p;ds.extend(t*v for v in old)
    return ds


def complete_grids(M,N):
    delta=M-N;upper=(N-1)//delta
    if upper<1:return 0,[]
    fs=dict(factor(N))
    for p,e in factor(delta).items():fs[p]=fs.get(p,0)+e
    grids=[]
    for ax in range(1,upper+1):
        K=N-delta*ax;merged=fs.copy()
        for p,e in factor(1+ax).items():merged[p]=merged.get(p,0)+2*e
        groups=[{},{}];size=[1,1]
        for p,e in sorted(merged.items(),key=lambda t:-t[1]):
            i=int(size[1]<size[0]);groups[i][p]=e;size[i]*=e+1
        left,right=map(divisors,groups);total=N*delta*(1+ax)**2
        # (K*b-M*a) is a divisor of total; index the second half of its prime factors.
        residue_indexes={}
        a_values=divisors(factor(ax))
        for part in left:
            common=gcd(part,K);modulus=K//common
            if modulus not in residue_indexes:
                bucket=defaultdict(list)
                for d in right:bucket[d%modulus].append(d)
                residue_indexes[modulus]=bucket
            inverse=pow(part//common,-1,modulus) if modulus>1 else 0
            for a in a_values:
                x=ax//a
                top=-M*a
                if top%common:continue
                residue=top//common*inverse%modulus
                for second in residue_indexes[modulus].get(residue,()):
                    u=part*second;v=total//u
                    b,rem=divmod(u+M*a,K)
                    y,rem_y=divmod(v+M*x,K)
                    if rem or rem_y or not a<b or not x<y:continue
                    assert N*(1+a*x)*(1+b*y)==M*(1+b*x)*(1+a*y)
                    grids.append((a,b,x,y))
    return upper,grids


def shape(a,c,u,v):
    return Fraction((1+a*u)*(1+c*v),(1+c*u)*(1+a*v))


def solve(abc,marks,u,v):
    a,b,c=abc
    R=shape(a,c,u,v);S=shape(a,b,u,v)
    cutoff,grids=complete_grids(R.numerator,R.denominator)
    tested=0;charts=[]
    for lo,hi,x,y in grids:
        for first,low,high,s in ((u,a,c,S),(v,c,a,R/S)):
            top=s.numerator*(1+lo*y)-s.denominator*(1+lo*x)
            bot=s.denominator*y*(1+lo*x)-s.numerator*x*(1+lo*y)
            if bot<=0:continue
            mid,rem=divmod(top,bot)
            if rem or not lo<mid<hi:continue
            tested+=1
            g=gcd(gcd(lo,mid),hi);target=tuple(t//g for t in [lo,mid,hi])
            marked={}
            for old in marks:
                t=shape(low,high,first,old)
                numerator=g*(t.numerator*(1+hi*x)-t.denominator*(1+lo*x))
                denominator=t.denominator*hi*(1+lo*x)-t.numerator*lo*(1+hi*x)
                if not denominator:continue
                n,r=divmod(numerator,denominator)
                if r or n<=0:continue
                value=prod(1+z*n for z in target)
                if isqrt(value)**2==value:marked[old]=n
            if u in marked and v in marked:
                charts.append([target,sorted(marked.items())])
    return [abc,[u,v],[R.numerator,R.denominator],cutoff,len(grids),tested,charts]


if __name__=='__main__':
    models=json.loads(Path(sys.argv[1]).read_text())
    retain=int(sys.argv[2])
    for row in models:
        abc=row['abc'];marks=sorted(row['marks'])
        endpoints={ (group[0],group[-1]) for group in combinations(marks,retain)}
        for u,v in sorted(endpoints):
            print(json.dumps(solve(abc,marks,u,v),separators=(',',':')),flush=True)
