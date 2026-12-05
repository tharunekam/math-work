"""Finite checks for Shearer exchangeable thinning and triangle-free template quotients.

Uses only the Python standard library.
All expectations, inequalities and independence numbers use exact arithmetic.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb
import json
import random



@cache
def score(d):
    if d == 0:
        return Fraction(1)
    return (1+d*(d-1)*score(d-1))/(d*d+1)


def adjacency(n, edges):
    adj=[0]*n
    for i,j in edges:
        adj[i]|=1<<j
        adj[j]|=1<<i
    return tuple(adj)

def test_graphs():
    for n in range(7):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            adj=adjacency(n,[e for i,e in enumerate(edges) if mask>>i&1])
            if n<6 or triangle_free(adj):yield adj


def independent_sets(adj):
    return [s for s in range(1 << len(adj))
            if all(not (s >> i & 1 and s & n) for i,n in enumerate(adj))]


def triangle_free(adj):
    return all(not (adj[i] & adj[j]) for i in range(len(adj)) for j in range(i)
               if adj[i] >> j & 1)


def partitions(n):
    if n == 0:
        yield ()
        return
    for part in partitions(n-1):
        for label in range(max(part, default=-1)+2):
            yield (*part, label)


def quotient(adj, part):
    out=[0]*(max(part,default=-1)+1)
    for i in range(len(adj)):
        for j in range(i):
            if adj[i] >> j & 1:
                if part[i]==part[j]:
                    return None
                out[part[i]] |= 1<<part[j]
                out[part[j]] |= 1<<part[i]
    return out


def maximal(adj):
    return all(adj[i]>>j&1 or adj[i]&adj[j] for i in range(len(adj)) for j in range(i))


def audit():
    counts=dict(graphs=0, subsets=0, order_expectations=0, triangle_free=0,
                saturated=0, quotient_partitions=0, weighted_blowups=0)
    rng=random.Random(165)
    for adj in test_graphs():
        n=len(adj); counts['graphs']+=1
        phi=sum(score(m.bit_count()) for m in adj)
        sums=[Fraction(0) for _ in range(n+1)]
        for s in range(1<<n):
            subs=sum(score((m&s).bit_count()) for i,m in enumerate(adj) if s>>i&1)
            sums[s.bit_count()]+=subs;counts['subsets']+=1
        for s,value in enumerate(sums):
            assert value/comb(n,s)<=phi
            counts['order_expectations']+=1
        if not triangle_free(adj):
            continue
        counts['triangle_free']+=1
        if maximal(adj):
            counts['saturated']+=1
            for part in partitions(n):
                target=quotient(adj,part)
                same=all(part[i]!=part[j] or adj[i]==adj[j]
                         for i in range(n) for j in range(i))
                assert (target is not None and triangle_free(target))==same
                counts['quotient_partitions']+=1
        if n==0 or (n>3 and counts['triangle_free']%17): continue
        base_sets=independent_sets(adj)
        for _ in range(2):
            w=tuple(rng.choice((1,1,2)) for _ in adj)
            fibres=[i for i,r in enumerate(w) for _ in range(r)]
            edges=[(i,j) for i,j in combinations(range(len(fibres)),2)
                   if adj[fibres[i]]>>fibres[j]&1]
            weighted=max(sum(w[i] for i in range(n) if s>>i&1) for s in base_sets)
            assert max(s.bit_count() for s in independent_sets(adjacency(len(fibres),edges)))==weighted
            sparse=[edge for edge in edges if rng.randrange(4)!=0]
            assert max(s.bit_count() for s in independent_sets(adjacency(len(fibres),sparse)))>=weighted
            counts['weighted_blowups']+=1
    adj=adjacency(8, [(i,(i+1)%8) for i in range(8)]+[(i,i+4) for i in range(4)])
    assert triangle_free(adj) and maximal(adj) and len(set(adj))==8
    assert max(s.bit_count() for s in independent_sets(adj))==3
    # Vertex-specific selection can improve the score: take all leaves of K1,3.
    assert score(3)+3*score(1)<3
    counts['wagner']={'n':8,'alpha':3,'twin_classes':8}
    counts['star']={'whole_score':str(score(3)+3*score(1)),'leaf_score':'3'}
    return counts

if __name__=='__main__':
    print(json.dumps(audit(),indent=2,sort_keys=True))
