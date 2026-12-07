#!/usr/bin/env python3
"""Exact integer-coordinate regression for the disk and finite-label lemmas."""
from collections import Counter
from itertools import combinations, product
import json

def squared(x, y):
    return sum((a-b)**2 for a, b in zip(x,y))

origin = (0,0)
centres = [origin, (4,0), (-4,0), (0,4), (0,-4)]
radii_squared = [25,73,73,73,73]
grid = list(product(range(-9,10), repeat=2))
boundary = sorted(x for x in grid
    if all(squared(x,c)<=r for c,r in zip(centres,radii_squared))
    and sum(squared(x,c)==r for c,r in zip(centres,radii_squared))>=2)
assert boundary == sorted((a,b) for a,b in product(range(-4,5),repeat=2)
    if sorted([abs(a),abs(b)])==[3,4])
assert len(boundary) == 2*(len(centres)-1)

A = list(product(range(-2,5),repeat=2))
W = [(0,0),(2,0),(0,2)]
P = [1,4]  # squared radii
J = 4
alphabet = 2*len(P)*J
events = {}
for x in A:
    hits = [i for i,w in enumerate(W) if squared(x,w) in P]
    blockers = [i for i,w in enumerate(W) if squared(x,w)>=min(P)]
    assert len(blockers) < J
    for i,j in combinations(hits,2):
        events[x,i,j] = (P.index(squared(x,W[i])),P.index(squared(x,W[j])),
                         set(blockers)-{i,j})
survivals = Counter()
total_selected = 0
total_visible = 0
max_boundary = 0
for labels in product(range(alphabet),repeat=len(W)):
    selected = [(W[i],P[tag]) for i,tag in enumerate(labels) if tag<len(P)]
    visible = []
    for (x,i,j),(first,second,others) in events.items():
        if labels[i]==first and labels[j]==second and all(labels[k]>=len(P) for k in others):
            visible.append(x)
            survivals[x,i,j] += 1
            assert all(squared(x,c)<=r for c,r in selected)
            assert sum(squared(x,c)==r for c,r in selected)==2
    assert len(set(visible))==len(visible)
    assert len(visible)<=2*len(selected)
    total_selected += len(selected)
    total_visible += len(visible)
    max_boundary=max(max_boundary,len(visible))
N=alphabet**len(W)
assert events and set(survivals)==set(events)
assert min(survivals.values())*8*len(P)**2*J**2 >= N
assert total_selected*(2*J)==N*len(W)
print(json.dumps(dict(five_disk_boundary=boundary, exact_sharp_count=len(boundary),
    finite_labellings=N, hit_pairs=len(events), minimum_surviving_labellings=min(survivals.values()),
    total_selected=total_selected, total_visible=total_visible, maximum_visible=max_boundary),sort_keys=True))
