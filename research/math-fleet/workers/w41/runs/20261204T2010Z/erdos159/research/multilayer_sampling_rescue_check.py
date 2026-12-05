#!/usr/bin/env python3
"""Enumerate label retention and priorities; build a genuine multilayer affine fixture."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations
from math import factorial, prod
import json

from c4_only_pentagon_check import c4_free, opposite
from pentagon_depth_check import graph, indices, expand, edges_of
from opposite_label_sampling_check import survival_integral, subsets


def check_sampling(adj, chain, U, counts):
    whole = (1 << len(adj))-1
    assert c4_free(adj)
    B, current = 0,whole
    for u,v in chain:
        B |= current & adj[u] & ~(adj[v] | (1 << v))
        B |= current & adj[v] & ~(adj[u] | (1 << u))
        current = opposite(adj,current,u,v)
    assert U & ~current == 0
    vertices, labels = list(indices(U)),list(indices(B))
    support = {x: B & adj[x] for x in vertices}
    assert all(s.bit_count()==2*len(chain) for s in support.values())
    active = 0
    for s in support.values():
        active |= s
    rates = {b: F(1+(b % 3),4) for b in labels}
    th = lambda mask: prod((rates[b] for b in indices(mask)),start=F(1))
    def own_formula(x):
        return th(support[x])*survival_integral(
            [th(support[y] & ~support[x]) for y in indices(adj[x] & U)])
    @cache
    def conditional(Z):
        selected_count = Counter()
        free_count = Counter()
        for order in permutations(indices(Z)):
            earlier = chosen = 0
            for x in order:
                if not adj[x] & earlier:
                    chosen |= 1 << x
                earlier |= 1 << x
            for x in indices(chosen):
                selected_count[x] += 1
            for b in labels:
                if not adj[b] & chosen:
                    free_count[b] += 1
            counts['terminal_orders'] += 1
        normal = factorial(Z.bit_count())
        probs = {x:F(selected_count[x],normal) for x in vertices}
        free = {b:F(free_count[b],normal) for b in labels}
        for b in labels:
            N = Z & adj[b]
            pending = N
            p = F(1)
            while pending:
                x = next(indices(pending))
                C = (1 << x) | (adj[x] & N)
                assert C.bit_count() <= 2
                pending &= ~C
                p *= 1-sum(F(1,1+(adj[y]&Z).bit_count()) for y in indices(C))
                counts['neighbor_components_size_'+str(C.bit_count())] += 1
            assert free[b] == p
            if (adj[b] & Z) and p > 0:
                counts['positive_rescue_with_surviving_neighbor'] += 1
        return probs,free
    mass = F(0)
    selected = {x:F(0) for x in vertices}
    for retained in subsets(active):
        weight = th(retained)*prod((1-rates[b] for b in indices(active & ~retained)),start=F(1))
        Z = sum(1 << x for x,s in support.items() if not s & ~retained)
        probabilities,_ = conditional(Z)
        for x in vertices:
            selected[x] += weight*probabilities[x]
        mass += weight
        counts['retentions'] += 1
    assert mass == 1 and all(selected[x] == own_formula(x) for x in vertices)
    counts['instances'] += 1


def affine(seed,t,k,counts):
    h = len(seed)
    n0 = h*t*t
    edges = []
    for i in range(t):
        for j in range(t):
            first = h*(t*i+j)
            edges.extend((first+x,first+y) for x,y in edges_of(seed,(1<<h)-1))
    n = n0
    for step in range(k):
        before = n
        u,v = n,n+1
        n += 2
        for slope,base in ((2*step,u),(2*step+1,v)):
            rows = n
            n += t*h+(before-n0)
            for s in range(t*h+(before-n0)):
                edges.append((base,rows+s))
            for x in range(before):
                if x<n0:
                    block,typ = divmod(x,h)
                    i,j = divmod(block,t)
                    label = typ*t+(i+slope*j)%t
                else:
                    label = t*h+x-n0
                edges.append((rows+label,x))
        edges.append((u,v))
        adj = graph(n,edges)
        assert n-n0 == (t*h+1)*(3**(step+1)-1)
        assert opposite(adj,(1 << n)-1,u,v) == (1<<before)-1
        # Check only pairs having a common neighbor, using sparse traversal.
        seen = set()
        for row in adj:
            for x,y in combinations(indices(row),2):
                assert not adj[x] & (1<<y) and (x,y) not in seen
                seen.add((x,y))
        counts['affine_layers'] += 1
    return {'seed_order':h,'prime':t,'depth':k,'terminal_order':n0,'ambient_order':n}


def main():
    counts = Counter()
    # Two matched components in U, with a triangle on one side.
    term = [(0,1),(0,4),(1,5),(2,6),(3,7)]
    left = [0,0,0,0,1,2,3,4]
    pole_u,pole_v = 8,9
    edges = list(term)+[(8,9)]+[(8,10+j) for j in range(5)]+[(9,15+j) for j in range(8)]
    edges += [(x,10+left[x]) for x in range(8)]+[(x,15+x) for x in range(8)]
    base = graph(23,edges)
    for selection in ((0,1,2,4,5,6),(0,2,3,4,6,7)):
        U = sum(1<<x for x in selection)
        check_sampling(base,[(pole_u,pole_v)],U,counts)
    fixture = graph(9,[(0,1),(0,2),(0,3),(1,4),(1,5),(2,6),(4,6),(2,7),
                       (5,7),(3,8),(4,8),(6,7),(6,8)])
    check_sampling(expand(fixture),[(27,28),(0,1)],(1<<6)|(1<<7)|(1<<8),counts)
    seed = graph(5,[(x,(x+1)%5) for x in range(5)])
    examples = [affine(seed,5,2,counts),affine(seed,7,3,counts)]
    assert counts['neighbor_components_size_2'] and counts['positive_rescue_with_surviving_neighbor']
    print(json.dumps({'checks':counts,'affine':examples},indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
