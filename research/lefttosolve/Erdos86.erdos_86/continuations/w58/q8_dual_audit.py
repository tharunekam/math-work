"""Audit one or more Q8 dual archives directly on endpoint pairs, with integers only."""
from collections import Counter
import gzip
from itertools import combinations
import json
from pathlib import Path
import sys


def main():
    if len(sys.argv)<3:
        raise SystemExit('usage: q8_dual_audit.py local_masks.txt archive.jsonl.gz [...]')
    masks = [int(s,16) for s in Path(sys.argv[1]).read_text().split()]
    edges = [(x,x^(1<<i)) for i in range(8) for x in range(256) if not x&(1<<i)]
    order = {edge:k for k,edge in enumerate(edges)}
    faces = []
    for i,j in combinations(range(8),2):
        a,b = 1<<i,1<<j
        for x in range(256):
            if not x & (a|b):
                faces.append(tuple(order[e] for e in
                                   ((x,x^a),(x,x^b),(x^a,x^a^b),(x^b,x^b^a))))
    assert len(edges)==1024 and len(faces)==1792
    graphs = [set(k for k in range(1024) if m>>k&1) for m in masks]
    assert all(len(g)==682 and all(not all(e in g for e in f) for f in faces) for g in graphs)
    for name in sys.argv[2:]:
        cases = set();bounds = Counter();free_count = None
        with gzip.open(name,'rt') as source:
            for line in source:
                seed,axes,den,dual = json.loads(line)
                assert 0<=seed<len(graphs) and axes not in (0,255) and den>=1
                if free_count is None:
                    free_count = axes.bit_count()
                assert axes.bit_count() == free_count and (seed,axes) not in cases
                cases.add((seed,axes));g = graphs[seed]
                weights = [0]*1024
                rhs = 0;last = -1
                for j in range(0,len(dual),2):
                    f,w = dual[j:j+2]
                    assert type(f) is int and type(w) is int and last<f<1792 and w>0
                    last = f
                    rhs += 3*w
                    for e in faces[f]:
                        if axes & (1<<(e//128)):
                            weights[e] += w
                        else:
                            assert e in g
                            rhs -= w
                fixed = 0
                for e in range(1024):
                    if axes & (1<<(e//128)):
                        rhs += max(0,den-weights[e])
                    else:
                        fixed += e in g
                bounds[fixed+rhs//den] += 1
        expected = {(k,sum(1<<i for i in a)) for k in range(len(masks))
                    for a in combinations(range(8),free_count)}
        assert cases == expected
        print(f'{free_count} free directions, {len(cases)} cases, global upper bounds {sorted(bounds.items())}')


if __name__ == '__main__':
    main()
