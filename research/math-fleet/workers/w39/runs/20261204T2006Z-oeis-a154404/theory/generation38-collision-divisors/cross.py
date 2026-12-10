"""Second exact partition: grouped products, independent recurrence and reflection grouping.
The period-capacity inventory and outer rational summation are reused from run_table.
"""
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd, prod
import run_table as core

checks=0

def other(n,ws,r):
    global checks
    # Form the raw weighted distribution first, then merge reflection classes
    # using a separate visited-set traversal. Compute Fibonacci values by recurrence.
    weights=Counter()
    for u in range(n):
        if gcd(u,n)==1:
            for m,w in ws:weights[m*u%n]+=w
    den=sum(weights.values()); vals=[0,1]
    for i in range(2,n):vals.append((vals[-1]+vals[-2])%r)
    # Zero exponents are checked directly modulo the whole primitive cofactor;
    # the scalar matrix criterion ensures the same answer at every prime.
    assert all(gcd(r,vals[s]) in (1,r) for s in weights)
    group=[[],[]]; done=set()
    for s,w in sorted(weights.items()):
        if s in done or vals[s]%r==0:continue
        if s%2:t=(n-s)%n
        elif n%4==0:t=(n//2-s)%n
        else:t=s
        assert vals[s]%r==vals[t]%r
        done.update((s,t)); group[s%2].append((s,w+(weights[t] if t!=s else 0)))
    base=max((w for g in group for s,w in g),default=0)
    # For every weight threshold, the product of the eligible differences has
    # exactly their union of prime supports. Process products rather than individual gcds.
    products=defaultdict(lambda:1);count=0
    for s,w in group[0]:
        for t,v in group[1]:
            if w+v>base:products[w+v]=products[w+v]*(vals[s]-vals[t])%r;count+=1
    rem=r;out=[]
    for w,d in sorted(products.items(),reverse=True):
        before=rem
        while (g:=gcd(rem,d))!=1:rem//=g
        if before!=rem:out.append((Q(w,den),before//rem))
    if rem!=1:out.append((Q(base,den),rem))
    want,_=core.original_partition(n,ws,r)
    assert out==want,(n,out,want)
    checks+=1
    return out,count

if __name__=='__main__':
    core.original_partition=core.partition;core.partition=other
    s=json.load(open('result.json'))
    for name in ['odd','even']:
        r=core.run(s[name]['weights']);assert r['table']==s[name]['table'];assert r['old_table']==s[name]['old_table'];assert r['improved_profiles']==s[name]['improved_profiles']
        print(name,'agrees',len(r['table']),'rows;',checks,'cumulative cofactor partitions',flush=True)
