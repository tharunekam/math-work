#!/usr/bin/env python3
"""Exact opposite-depth and suspension checks. Standard library, integer arithmetic."""

from collections import Counter
from functools import cache
from itertools import combinations
import json

from pentagon_branch_check import (generalized_petersen, length_nine_example, make_graph,
                                  small_graphs, vertices)


def opposite(adj, mask, u, v):
    L, R = adj[u] & mask, adj[v] & mask
    return sum(1 << w for w in vertices(mask & ~(L | R))
               if adj[w] & L and adj[w] & R)


def depth_stats(adj, counts):
    @cache
    def alpha(S):
        if not S:
            return 0
        u = max(vertices(S), key=lambda x: (adj[x] & S).bit_count())
        remaining = S ^ (1 << u)
        return max(alpha(remaining), 1+alpha(remaining & ~adj[u]))

    @cache
    def depth(S):
        return max((1+depth(O) for u in vertices(S) for v in vertices(adj[u] & S)
                    if u < v and (O := opposite(adj,S,u,v))), default=0)

    full = (1 << len(adj))-1
    r, a = depth(full), alpha(full)
    assert r == 0 or 4*r-2 <= a
    if a:
        q = 2*3**r
        assert len(adj)**q <= 4**q*a**(2*q-1)
    counts['graphs'] += 1
    counts[f'depth_{r}'] += 1
    return r,a


def suspension(seed, reservoir, p, t):
    """All reservoir blocks use an explicit unmatched line for their designated arm."""
    h = len(seed)
    assert p >= 2 and len(reservoir) <= h and t > 2*h
    edges = [(0,1)]
    arms = 2*t*h
    first = 2 + arms
    L = lambda i,s: 2+i*h+s
    R = lambda j,s: 2+t*h+j*h+s
    edges += [(0,L(i,s)) for i in range(t) for s in range(h)]
    edges += [(1,R(j,s)) for j in range(t) for s in range(h)]
    reserve_places = set()
    matching = []
    for i in range(t):
        for j in range(t):
            shift = (j-i) % t
            reserve = shift < 2*h
            graph = reservoir if reserve else seed
            labels = list(range(len(graph)))
            if reserve:
                s = shift % h
                # First line has index zero and is unmatched in the incidence graph.
                if s < len(labels):
                    labels[0],labels[s] = labels[s],labels[0]
                else:
                    labels[0] = s
                matching.append((L(i,s) if shift < h else R(j,s), first))
                for x in range(p):
                    for y in range(p):
                        if x or y:
                            point = p*p + x*p+y-1
                            line = x*p+(y-x*x) % p
                            matching.append((first+point,first+line))
                reserve_places.add((i,j))
            for x,s in enumerate(labels):
                edges.extend([(L(i,s),first+x),(R(j,s),first+x)])
                edges.extend((first+x, first+y) for y in vertices(graph[x]) if x<y)
            first += len(graph)
    adj = make_graph(first,edges)
    assert len({x for pair in matching for x in pair}) == 2*len(matching)
    assert all(adj[x] & (1 << y) for x,y in matching)
    assert len(reserve_places) == 2*h*t
    return adj


def reserve_graph(p):
    # Labels 0,...,p²-1 are the lines; omit point (0,0).
    return make_graph(2*p*p-1, [(m*p+(y-m*x) % p, p*p+x*p+y-1)
                               for x in range(p) for y in range(p) if x or y
                               for m in range(p)])


def suspend_once(seed):
    n = len(seed)
    edges = [(0,1)]
    for x in range(n):
        left, center, right = 2+3*x, 3+3*x, 4+3*x
        edges += [(0,left),(left,center),(center,right),(right,1)]
        edges += [(center,3+3*y) for y in vertices(seed[x]) if x<y]
    return make_graph(2+3*n,edges)


def main():
    counts = Counter()
    for adj in small_graphs([],6):
        depth_stats(adj,counts)
    extra = {}
    c5 = make_graph(5,[(i,(i+1)%5) for i in range(5)])
    for name,adj in [('Petersen',generalized_petersen(5,2)),
                     ('suspended_C5',suspend_once(c5)),
                     ('cyclic_three_branch_9',length_nine_example()),
                     ('dodecahedron',generalized_petersen(10,2))]:
        r,a = depth_stats(adj,Counter())
        extra[name] = {'depth':r,'alpha':a}
    p = 2
    seed = generalized_petersen(5,2)
    h,t = len(seed), 23
    reserve = reserve_graph(p)
    adj = suspension(seed,reserve,p,t)
    # Girth follows directly from triangle/codegree counts for every actual edge
    # and every pair with a common neighbor, using sparse adjacency lists.
    common = set()
    for u,row in enumerate(adj):
        for v,w in combinations(vertices(row),2):
            assert not (adj[v] & (1 << w)) and (v,w) not in common
            common.add((v,w))
    n = len(adj)
    full = (1 << n)-1
    loads = [opposite(adj,full,u,v).bit_count() for u in (0,1)
             for v in vertices(adj[u]) if v>1]
    pivot = opposite(adj,full,0,1)
    reserve_blocks = 2*h*t
    old_count = (t*t-reserve_blocks)*h+reserve_blocks*len(reserve)
    assert pivot.bit_count() == old_count
    assert max(loads) < old_count
    # Non-pole edges obey the rigorous product-of-degrees bound.
    for u in range(2,n):
        for v in vertices(adj[u]):
            if v>u:
                assert (adj[u].bit_count()-1)*(adj[v].bit_count()-1) < old_count
    b = (t*t-reserve_blocks)*4 + reserve_blocks*p*p  # Petersen and reservoir maxima
    family = {'vertices':n, 'pivot_opposites':old_count,'minimum_degree':min(row.bit_count() for row in adj),
              'seed_blocks':t*t-reserve_blocks,'reservoir_blocks':reserve_blocks,
              'largest_other_pole_edge_load':max(loads),'alpha_opposite':b,'alpha_ambient':b+1}
    print(json.dumps({'exhaustive':counts,'examples':extra,'suspension':family},indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
