"""Independent rank-four interval duals and fixed-shift polynomial tail."""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sys

@lru_cache(None)
def sparse(n,h):
    return {sum(t) for j in range(h+1) for t in combinations([1<<i for i in range(n)],j)}

def alphabet(s):
    # Three binary coins up to 2^s either carry below the top, or carry two
    # copies of the top to 2^(s+1), with at most one further coin.
    return sparse(s+1,3)|{1<<(s+1)}|{(1<<(s+1))+(1<<i) for i in range(s+1)}

@lru_cache(None)
def permitted(d):
    # Deliberately use only ordinary masks with all bit positions through 14.
    # For s >= 28 their sums are < B/4096 and their smallest bit is <= B/16384.
    M=sorted(sparse(15,3))
    f=set()
    for a in M:
        i=bisect_left(M,a-d+1);j=bisect_left(M,a)
        f.update(a-b for b in M[i:j])
    return (d-1)-len(f)

def upper(s,w,d,shift):
    E=alphabet(s);events=Counter()
    for e in E:
        events[shift-e]+=1
        events[shift+w-e]-=1
    ks=sorted(events);group={};count=0
    for a,b in zip(ks,ks[1:]):
        count+=events[a]
        if count:
            for j in range(a//d,(b-1)//d+1):
                group[j]=max(count,group.get(j,0))
    weights=Counter(group.values())
    limit=2*permitted(d)
    if limit==0:return [s,w,d,shift,0,1,sum(k*v for k,v in weights.items())]
    den=64
    def price(p):
        tot=limit*p
        for val,mul in weights.items():
            k=(den*val+p-1)//p
            tot+=mul*(den*val*k-p*(k*(k-1)//2))
        return tot             # integer numerator, convex (no floor before search)
    low,high=1,den*max(weights)
    while high-low>5:
        a=low+(high-low)//3;b=high-(high-low)//3
        if price(a)<=price(b):high=b
        else:low=a
    val,p=min((price(i),i) for i in range(low,high+1))
    return [s,w,d,shift,p,den,val//den]

def tail(s):
    def P(i):
        m=sum(comb(i+1,j) for j in range(4))+i+2
        return 1196+2*m*m
    ds=[P(i) for i in range(s,s+7)];num=0
    while ds:
        num+=ds[0]
        ds=[b-a for a,b in zip(ds,ds[1:])]
    return Fraction(2*num,1<<s)

if __name__=='__main__':
    s,w=map(int,sys.argv[1:3])
    for d in map(int,sys.argv[3:]):
        r=upper(s,w,d,0)
        print(r,flush=True)
