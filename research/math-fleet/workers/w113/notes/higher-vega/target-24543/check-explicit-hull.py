"""Replay an integer portfolio on the supplied ordered physical capacity rays."""
import argparse
import json
from hashlib import sha256
from pathlib import Path


def verify(vertices, neighbor_masks, proof):
    n = len(neighbor_masks)
    assert len(vertices) == proof['n'] and all(len(v) == n for v in vertices)
    assert all(mask >= 0 and mask < (1 << n) and not (mask >> i & 1)
               for i, mask in enumerate(neighbor_masks))
    assert all((neighbor_masks[i] >> j & 1) == (neighbor_masks[j] >> i & 1)
               for i in range(n) for j in range(i))
    total = [sum(v) for v in vertices]
    vectors = []
    weights = []
    for term in proof['terms']:
        assert term['kind'] == 'physical'
        w = int(term['weight'])
        assert w > 0 and len(term['endpoint']) == len(vertices)
        half, slopes = [], []
        for v, mass, encoded in zip(vertices, total, term['endpoint'], strict=True):
            mask, pivot = divmod(encoded, n + 1)
            assert 0 <= mask < 1 << n and not (mask >> pivot & 1)
            x = [2 * t * (mask >> j & 1) for j, t in enumerate(v)]
            if pivot < n:
                x[pivot] = mass - sum(x)
            assert sum(x) == mass and all(0 <= z <= 2*t for z, t in zip(x,v,strict=True))
            half.append(x)
            slopes.append([sum(x[j] for j in range(n) if m >> j & 1) for m in neighbor_masks])
        weights.append(w)
        vectors.append((half,slopes))
    denom = sum(weights); equalities = 0; lowest = None
    for i in range(len(vertices)):
        for j in range(i+1):
            mixed = sum(w * sum(a*b for a,b in zip(h[i],d[j],strict=True))
                        for w,(h,d) in zip(weights,vectors,strict=True))
            slack = 4*denom*total[i]*total[j] - 25*mixed
            assert slack >= 0,(i,j,slack)
            equalities += slack == 0
            lowest = slack if lowest is None else min(lowest,slack)
    return dict(vertices=len(vertices),terms=len(weights),boxed_halves=len(vertices)*len(weights),
                unordered_pairs=len(vertices)*(len(vertices)+1)//2,exact_equalities=equalities)

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('fixture',type=Path);parser.add_argument('leaf',type=Path)
    args=parser.parse_args()
    f=json.loads(args.fixture.read_bytes());leaf=json.loads(args.leaf.read_bytes())
    if 'vertices' in f:
        vertices, neighbors = f['vertices'], f['neighborMasks']
    else:
        flat = f['old'] + [f['added']]
        vertices, neighbors = [flat[k] for k in f['targetOrder']], f['nb']
    receipt=verify(vertices,neighbors,leaf.get('proof',leaf))
    print(json.dumps(dict(**receipt,index=f['index'],path=f['path'],leaf_sha256=sha256(args.leaf.read_bytes()).hexdigest(),
                          fixture_sha256=sha256(args.fixture.read_bytes()).hexdigest()),separators=(',',':')))
