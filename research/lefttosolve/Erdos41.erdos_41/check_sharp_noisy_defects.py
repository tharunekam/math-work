"""Exact graph counts by inclusion-exclusion on large, genuine Bose--Chowla rows."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb
from random import Random
import json


def bose(p):
    # For cubics over a prime field, testing all roots suffices for irreducibility.
    a,b=next((a,b) for a in range(1,p) for b in range(1,p)
             if all((x**3+a*x+b)%p for x in range(p)))
    zero=(0,0,0)
    one=(1,0,0)
    def mul(u,v):
        d=[0]*5
        for i,x in enumerate(u):
            for j,y in enumerate(v):d[i+j]+=x*y
        for i in (4,3):
            d[i-2]-=a*d[i]
            d[i-3]-=b*d[i]
        return tuple(x%p for x in d[:3])
    def power(x,e):
        result=one
        while e:
            if e%2:result=mul(result,x)
            x=mul(x,x)
            e//=2
        return result
    order=p**3-1
    rem=order
    factors=[]
    i=2
    while i*i<=rem:
        if rem%i==0:
            factors.append(i)
            while rem%i==0:rem//=i
        i+=1
    if rem>1:factors.append(rem)
    theta=next(z for k in range(1,p) for j in range(p) for i in range(p)
               if (z:=(i,j,k))!=zero and all(power(z,order//q)!=one for q in factors))
    wanted={((theta[0]+u)%p,theta[1],theta[2]) for u in range(p)}
    values=[]
    z=one
    for e in range(order):
        if z in wanted:values.append(e)
        z=mul(z,theta)
    assert z==one and len(values)==p
    sums=list(map(sum,combinations_with_replacement(values,3)))
    assert len(sums)==len(set(sums))
    return values


def disjoint_counts(vertices, key):
    cells=Counter()
    site=Counter()
    pairs=Counter()
    for t in vertices:
        k=key(t)
        cells[k]+=1
        for i in t:site[k,i]+=1
        for ij in combinations(t,2):pairs[k,ij]+=1
    def collision(values):return sum(n*(n-1)//2 for n in values)
    return collision(cells.values())-collision(site.values())+collision(pairs.values())


def audit(p):
    row=bose(p)
    vertices=list(combinations(range(p),3))
    R=max(row)
    rng=Random(701+p)
    results=[]
    for d in (p//2,3*p//4,p):
        anchors=[1<<i for i in range(d)]
        labels=anchors+[rng.randrange(1<<d) for _ in range(p-d)]
        r=d//3
        q=comb(p-r,2)*comb(p-r-2,2)
        for H in (4*R,2*R,R):
            def bucket(t):return sum(row[i] for i in t)//H
            B=len({bucket(t) for t in vertices})
            all_edges=disjoint_counts(vertices,bucket)
            good=disjoint_counts(vertices,lambda t:(bucket(t),labels[t[0]]^labels[t[1]]^labels[t[2]]))
            J=all_edges-good
            assert 2*B*J>=q*(r*(r-B)-3*B)
            if d>=12*(B+1):assert J*20736*B>=p**4*d**2
            results.append(dict(dimension=d,bins=B,edges=all_edges,violations=J,
                                nontrivialMatchingBound=(r*(r-B)>3*B)))
    lower=[]
    for m in (2,p//5,p//2):
        shifted=[x+(12*R if i<m else 0) for i,x in enumerate(row)]
        sums=list(map(sum,combinations_with_replacement(shifted,3)))
        assert len(sums)==len(set(sums))
        k=lambda t:sum(i<m for i in t)
        assert all(sum(shifted[i] for i in t)//(4*R)==3*k(t) for t in vertices)
        damage=sum(disjoint_counts((t for t in vertices if k(t)==j),lambda t:0) for j in range(1,4))
        one=disjoint_counts((t for t in vertices if k(t)==1),lambda t:0)
        assert one==comb(m,2)*comb(p-m,2)*comb(p-m-2,2)
        assert damage>=one and damage<=15*m*m*p**4
        lower.append(dict(freeCoordinates=m,deletedEdges=damage,oneAnchorOnEachSide=one))
    return dict(sites=p,diameter=max(row)-min(row),distinctMultisetSums=comb(p+2,3),
                upperBoundChecks=results,fourBinSharpness=lower)


if __name__=='__main__':
    print(json.dumps([audit(43),audit(67)],indent=2))
