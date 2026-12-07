"""Check digit guards, tight coordinate matchings, and actual integer B3 paths."""
from collections import defaultdict
from itertools import combinations_with_replacement, product
from math import comb
from random import Random
import json


def digits(value,b,L):
    result = []
    for _ in range(L):
        result.append(value % b)
        value //= b
    return tuple(result)


def code(row, b):
    n = 0
    for d in reversed(row):
        n=n*b+d
    return n


def word(x,y,b,L):
    carry = 0
    out = []
    for a,c in zip(digits(x,b,L),digits(y,b,L)):
        carry=(a+c+carry)//b
        out.append(carry)
    return tuple(out)


def budget_tests():
    count = 0
    for b,L in ((2,6),(3,5),(5,4)):
        for old in product((0,1),repeat=L):
            for actual in product((0,1),repeat=L):
                prev = 0
                charge = 0
                for t,c in zip(actual,old):
                    delta = t-c
                    charge += (1-2*c)*(b*delta-prev)
                    prev = delta
                distance = sum(x!=y for x,y in zip(old,actual))
                assert charge >= (b-1)*distance + abs(prev)
                assert (charge == 0) == (distance == 0)
                count += 1
    return count


def build(b, target):
    L=len(target)
    N=b**L
    previous=(0,)+target[:-1]
    rs=[b-1-(c!=d) for c,d in zip(previous,target)]
    columns=[[(u,v,r-u-v) for u in range(r+1) for v in range(r+1-u)] for r in rs]
    bucket=defaultdict(list)
    for t in product(*columns):
        u,v,w=zip(*t)
        bucket[(sum(u),sum(v))].append((u,v,w))
    options=max(bucket.values(),key=len)
    Random(184+N).shuffle(options)
    selected=[]; xs=set(); ys=set(); zs=set(); sums=set()
    for us,vs,ws in options:
        x=code(us,3*b); y=code(vs,3*b); z=x+y
        if x in xs or y in ys or z in zs or z in sums:
            continue
        if any(x+y0 in zs for y0 in ys) or any(x0+y in zs for x0 in xs):
            continue
        sums.update(x+y0 for y0 in ys)
        sums.update(x0+y for x0 in xs)
        sums.add(z)
        xs.add(x); ys.add(y); zs.add(z)
        selected.append((us,vs,ws))
        if len(selected) == 24:
            break
    triples=[]
    for u,v,w in selected:
        X=code([b-1-d if out else d for d,out in zip(u,target)],b)
        Y=code([b-1-d if out else d for d,out in zip(v,target)],b)
        Z=code([d if out else b-1-d for d,out in zip(w,target)],b)
        assert (X+Y)%N==Z and word(X,Y,b,L)==target
        triples.append((X,Y,Z))
    xf,yf,zf=zip(*triples)
    assert sum((x+y)%N in zf for x in xf for y in yf)==len(triples)
    # Explicit carry-preserving high role tags; radical separation of components.
    sites=[]
    for i,(x,y,z) in enumerate(triples):
        t=200*N*4**i
        sites.extend((t,t+10*N+x,t+50*N+x+y))
    unique=len({sum(a) for a in combinations_with_replacement(sites,3)})
    assert unique==comb(len(sites)+2,3)
    assert sites==sorted(sites)
    return dict(base=b,word=''.join(map(str,target)),turns=sum(x!=y for x,y in zip(previous,target)),
                largestWeightCell=len(options),constructedTriples=len(triples),rowSites=len(sites),
                checkedTripleSums=unique,modularCrossPairs=len(triples)**2)

examples=[(2,(0,)*9),(2,(0,0,1,1,1,1,0,0,0)),(2,(0,1,0,1,0,1,0,1)),
          (3,(0,0,0,0,0)),(3,(0,1,1,0,0)),(3,(1,0,1,0,1)),(4,(0,1,1,0))]
print(json.dumps({'allWordPairTests':budget_tests(),'taggedExamples':[build(*p) for p in examples]},indent=2))
