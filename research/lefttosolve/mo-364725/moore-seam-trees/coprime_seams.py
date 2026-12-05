#!/usr/bin/env python3
"""Recover a physical sector tree from any socket pairing of two Moore disks."""
from collections import defaultdict, deque
from itertools import combinations, permutations
from math import gcd
import json
import random

def bareiss(matrix):
    a = [row[:] for row in matrix]
    n = len(a)
    sign, previous = 1, 1
    for k in range(n - 1):
        i = next((i for i in range(k, n) if a[i][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                z = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                assert z % previous == 0
                a[i][j] = z // previous
        previous = a[k][k]
    return sign * a[-1][-1]

def select(p, q, pairing):
    assert 1 < p < q and gcd(p, q) == 1 and sorted(pairing) == list(range(p*q))
    # A socket is one of q lifts of a physical sector; B sockets group in p's.
    adj = defaultdict(dict)
    endpoints = []
    for edge, socket in enumerate(pairing):
        a, b = edge // q, p + socket // p
        endpoints.append((a,b))
        adj[a].setdefault(b,edge)
        adj[b].setdefault(a,edge)
    x = pow(q, -1, p)
    y = (q*x-1)//p
    chosen = {0}
    pos = {0}
    queue = deque([0])
    while queue and len(pos) < x:
        a = queue.popleft()
        for b in sorted(adj[a]):
            for t in sorted(adj[b]):
                if len(pos) == x:
                    break
                if t not in pos:
                    pos.add(t)
                    chosen.update((b,t))
                    queue.append(t)
    assert len(pos) == x
    neighbours = sorted({b for a in pos for b in adj[a]})
    for b in neighbours:
        if len(chosen) == x+y:
            break
        chosen.add(b)
    assert len(chosen) == x+y
    seen = {0}
    queue = deque([0])
    tree = []
    while queue:
        u = queue.popleft()
        for v, edge in sorted(adj[u].items()):
            if v in chosen and v not in seen:
                tree.append(edge)
                seen.add(v)
                queue.append(v)
    assert seen == chosen and len(tree) == len(chosen)-1
    rows = sorted(chosen)
    reduced = [[int(r == endpoints[e][0])-int(r == endpoints[e][1]) for e in tree]
               + [q if r < p else -p] for r in rows]
    det = bareiss(reduced)
    assert q*x-p*y == 1 and abs(det) == 1
    return dict(p=p,q=q,x=x,y=y,rows=rows,edge_ids=tree,det=det)

def check_prisms():
    # A genuine spherical boundary (tetrahedron) with a private inner layer
    # and a cone on its inner side. Face labels are vertices 0..3 and 4..7.
    triangles = list(combinations(range(4),3))
    ridges = defaultdict(set)
    tets = []
    stacks = {}
    for tri in triangles:
        stacks[tri] = []
        for j in range(3):
            cell = tuple(sorted((*tri[:j+1],*(v+4 for v in tri[j:]))))
            stacks[tri].append(len(tets))
            tets.append(cell)
        tets.append(tuple(v+4 for v in tri)+(8,))
    for i,cell in enumerate(tets):
        for r in combinations(cell,3):
            ridges[r].add(i)
    adj = defaultdict(set)
    for cells in ridges.values():
        if len(cells)==2:
            u,v=cells; adj[u].add(v);adj[v].add(u)
    def connected(sub):
        todo=[next(iter(sub))]; seen=set(todo)
        while todo:
            for j in adj[todo.pop()] & sub - seen:
                seen.add(j);todo.append(j)
        return seen==sub
    cases=0
    for order in permutations(range(4)):
        edges=[frozenset(order[:2]),frozenset(order[2:])]
        parts=[{i for i,t in enumerate(tets) if edge<=set(t)} for edge in edges]
        rest=set(range(len(tets)))-set.union(*parts)
        assert not parts[0]&parts[1] and all(connected(c) for c in [*parts,rest])
        for edge,part in zip(edges,parts):
            assert {tri for tri in triangles if ridges[tri]&part}=={tri for tri in triangles if edge<=set(tri)}
        cases+=1
    return cases

def main():
    rng=random.Random(364725)
    tests=0
    examples=[]
    for p in range(2,19):
        for q in range(p+1,24):
            if gcd(p,q)>1:
                continue
            pairing=list(range(p*q))
            for repetition in range(4):
                if repetition: rng.shuffle(pairing)
                result=select(p,q,pairing)
                tests+=1
                if (p,q) in ((5,7),(7,10),(11,19),(13,18)) and repetition==2:
                    examples.append(result)
    print(json.dumps(dict(socket_trees=tests,paired_physical_prism_tests=check_prisms(),examples=examples),indent=2))

if __name__=='__main__':
    main()
