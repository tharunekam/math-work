"""Construct and verify two disjoint external Steiner planes on a rooted direction packing."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
from templates import verify

def all_pairs(rows):
    return Counter(pair for triple in rows for pair in combinations(sorted(triple),2))

def materialize(blocks, template, out):
    centers = {tuple((0,2*d-1,2*d)) for d in range(1,67)}
    ambient = set(centers)
    planes = set()
    for block in blocks:
        inside = sorted(x for x in block if x <= 13)
        assert len(inside) in (0,1,3)
        order = inside + sorted(set(block) - set(inside))
        def physical(x):
            return 0 if x == 12 else 2*order[x//2]-1+x%2
        for row in template:
            ambient.add(tuple(sorted(physical(x) for x in row)))
        planes.add(tuple(sorted([0]+[2*d-1+s for d in block for s in (0,1)])))
    assert len(planes) == len(blocks)
    external = [tuple(2*d-1+s for d in range(1,14)) for s in (0,1)]
    assert not set(external[0]).intersection(external[1])
    planes.update(external)
    assert len(ambient) == 66+20*len(blocks)
    pairs=all_pairs(ambient)
    assert max(pairs.values()) == 1
    third={}
    for a,b,c in ambient:
        third[(a,b)],third[(a,c)],third[(b,c)]=c,b,a
    generators=0
    for plane in planes:
        points=set(plane)
        for u,v in combinations(plane,2):
            assert third[(u,v)] in points
        for triangle in combinations(plane,3):
            if triangle in ambient:
                continue
            hull=set(triangle)
            while True:
                extended=hull|{third[p] for p in combinations(sorted(hull),2)}
                if extended==hull:break
                hull=extended
            assert hull==points
            generators+=1
    assert generators == 260*len(planes)
    rows=''.join(' '.join(map(str,t))+'\n' for t in sorted(ambient))
    receipt=dict(ambient_points=133,root_blocks=len(blocks),root_lines=66,ambient_lines=len(ambient),
                 covered_pairs=len(pairs),missing_pairs=8778-len(pairs),repeated_pairs=0,
                 external_planes=external,verified_closed_planes=len(planes),
                 plane_triangle_hulls_verified=generators,lines_sha256=sha256(rows.encode()).hexdigest())
    if out:
        out.mkdir(exist_ok=True,parents=True)
        (out/'lines133.txt').write_text(rows)
        (out/'lifts.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt

def main():
    p=argparse.ArgumentParser(); p.add_argument('packing',type=Path); p.add_argument('--out',type=Path); args=p.parse_args()
    blocks=[tuple(map(int,l.split())) for l in args.packing.read_text().splitlines()]
    assert all(len(set(b))==6 and all(1<=d<=66 for d in b) for b in blocks)
    assert max(all_pairs(blocks).values())==1
    secants=[tuple(sorted(x for x in b if x<=13)) for b in blocks if sum(x<=13 for x in b)==3]
    assert all_pairs(secants)==Counter(combinations(range(1,14),2))
    source=Path(__file__).resolve().parent
    template=tuple(tuple(b) for b in json.loads((source/'templates.json').read_text())['templates']['3'])
    verify(template)
    assert (0,2,4) in template and (1,3,5) in template
    print(json.dumps(materialize(blocks,template,args.out)))

if __name__=='__main__':
    main()
