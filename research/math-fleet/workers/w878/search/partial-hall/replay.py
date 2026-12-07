#!/usr/bin/env python3
"""Reproduce a partial-layer Hall obstruction on the W878 normal form.
Uses sets and shortest paths, not the production C++ bit operations.
"""
from collections import deque
from itertools import combinations

N = 35
V = set(range(N))
ACTIVE = set(range(16)) | set(range(31, 35))
MASK = 4397
PATH = [(32,0,1),(32,8,1),(0,32,1),(8,32,1),(33,0,1),(33,12,1),
        (34,10,1),(34,4,1),(1,33,1),(4,34,1),(10,33,1),(12,34,1),
        (11,1,0),(13,1,0),(14,1,1),(14,11,0),(14,14,1),(9,13,0),
        (11,13,0),(13,13,1),(5,8,1),(2,9,1),(11,9,1),(6,11,1),(9,10,0)]

def graph(edges):
    a = [[set() for _ in V] for _ in range(2)]
    for p,l in edges:
        a[0][p].add(l); a[1][l].add(p)
    return a

def reach(a,s,v,k):
    seen = {(s,v)}; q = deque([(s,v,0)])
    while q:
        t,u,d = q.popleft()
        if d == k: continue
        for w in a[t][u]:
            if (1-t,w) not in seen:
                seen.add((1-t,w)); q.append((1-t,w,d+1))
    return seen

def choices(edges,forb):
    a=graph(edges)
    room=[{u for u in ACTIVE if len(a[s][u])<3} for s in range(2)]
    return {(p,l) for p in room[0] for l in room[1]
            if (p,l) not in forb and (1,l) not in reach(a,0,p,7)}

def main():
    edges={(20,26)}; forb=set()
    for i in range(2): edges.update([(20,24+i),(21+i,26)])
    for i in range(4): edges.update([(16+i,24+i//2),(21+i//2,27+i)])
    for i in range(8): edges.update([(16+i//2,16+i),(23+i,27+i//2)])
    for i in range(16): edges.update([(i,16+i//2),(23+i//2,i)])
    for i in range(4):
        for j in range(4):
            (edges if MASK>>(4*i+j)&1 else forb).add((31+i,31+j))
    for p,l,yes in PATH:
        assert (p,l) in choices(edges,forb)
        (edges if yes else forb).add((p,l))
    a=graph(edges); opt=graph(choices(edges,forb)); over=graph(edges|choices(edges,forb))
    assert max(len(row) for side in a for row in side)<=3
    for p,l in edges:
        g=graph(edges-{(p,l)})
        assert (1,l) not in reach(g,0,p,7)
    full_layers=0; old_hall_subsets=0
    for s in range(2):
        for v in V:
            ball={u for t,u in reach(over,s,v,4) if t==s}
            assert len(ball)>=31
            if v in ACTIVE and len(a[s][v])<3:
                cs=opt[s][v]; slots=bool(cs&set(range(8)))+bool(cs&set(range(8,16)))+min(3,len(cs&set(range(31,35))))
                assert slots>=3-len(a[s][v])
            layer={u for t,u in reach(a,s,v,2) if t==s and u!=v}
            if len(layer)==6:
                full_layers+=1
                fronts={y:{u for t,u in reach(over,s,y,2) if t==s} - layer - {v} for y in layer}
                for k in range(1,7):
                    for subset in combinations(sorted(layer),k):
                        old_hall_subsets+=1
                        assert len(set.union(*(fronts[y] for y in subset)))>=4*k
    s,v=1,4; layer={u for t,u in reach(a,s,v,2) if t==s and u!=v}
    assert len(layer)==4 and {10,28}<=layer
    fronts={y:{u for t,u in reach(over,s,y,2) if t==s} - layer - {v} for y in [10,28]}
    union=fronts[10]|fronts[28]
    assert union=={6,7,11,23,26,27,29}
    print({'mask':MASK,'prefix_decisions':len(PATH),'marked_edges':len(edges),'candidate_edges':len(choices(edges,forb)),
           'radius_tests':70,'full_layers':full_layers,'old_hall_subsets':old_hall_subsets,
           'side':s,'center':v,'known_layer':sorted(layer),'fronts':{y:sorted(f) for y,f in fronts.items()},'union_size':len(union),'required':8})
if __name__=='__main__': main()
