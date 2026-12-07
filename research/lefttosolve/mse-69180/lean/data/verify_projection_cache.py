"""Independently replay every sparse support and every strict nonincident separation with the standard library."""
import itertools
import json
from pathlib import Path

BASE = Path(__file__).resolve().parent


def sign(q):
    a, b = q
    m = 2*a+b
    if b >= 0 and m >= 0:
        return int(bool(b or m))
    if b <= 0 and m <= 0:
        return -1
    if m > 0:
        return 1 if m*m > 5*b*b else -1
    return 1 if 5*b*b > m*m else -1


def compare(a,b):
    return sign((a[0]-b[0],a[1]-b[1]))


def plus(p,v):
    return [(a+c,b+d) for (a,b),(c,d) in zip(p,v)]


def project(n,p):
    return [sum(x*v[k] for x,v in zip(n,p)) for k in (0,1)]


def run():
    if not __debug__:
        raise RuntimeError('run without -O, since this verifier uses assertions')
    world, full, bounds = [json.loads((BASE / name).read_text()) for name in
                            ('solid-phi4.json','global-projections.json','projection-ranges.json')]
    rods = world['rods']
    nodes = world['nodeCoordinates8']
    objects = [[plus(p,v) for v in world['connectorVertices8']] for p in nodes]
    objects.extend([[v[3] for v in rod['worldRows']] for rod in rods])
    endpoints = [{r['u'],r['v']} for r in rods]
    normals = full['normals']
    slots = [dict() for _ in objects]
    checked = 0
    for o, a, low_vertex, high_vertex, low, high in bounds['rows']:
        assert a not in slots[o]
        values = [project(normals[a],p) for p in objects[o]]
        assert low == values[low_vertex] and high == values[high_vertex]
        assert all(compare(low,x) <= 0 and compare(x,high) <= 0 for x in values)
        slots[o][a] = (low,high)
        checked += len(values)
    counts = [0,0,0]
    pair = 0
    for i,j in itertools.combinations(range(len(objects)),2):
        if (i < 57 <= j and i in endpoints[j-57]) or (i >= 57 and endpoints[i-57] & endpoints[j-57]):
            continue
        good = False
        for a,(lo,hi) in slots[i].items():
            if a in slots[j]:
                lo2,hi2 = slots[j][a]
                if compare(hi,lo2) < 0 or compare(hi2,lo) < 0:
                    good = True
                    break
        assert good, (i,j)
        counts[int(i>=57)+int(j>=57)] += 1
        pair+=1
    assert len(objects)==228 and pair == 24681 and checked==38916
    print('228 convex hulls, 112 integer directions,', len(bounds['rows']), 'support intervals.')
    print(checked, 'vertices checked against both interval endpoints.')
    print(*counts, 'nonincident node/node, node/strut, strut/strut pairs; exact total',pair)


if __name__=='__main__':run()
