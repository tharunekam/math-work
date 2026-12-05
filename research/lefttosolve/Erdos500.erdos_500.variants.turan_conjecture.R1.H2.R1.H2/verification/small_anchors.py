"""Search all simple heavy-label boundaries with up to four heavy vertices.

The four light labels have arbitrary pair completions on heavy vertices, then
four independent inner bits, with a final test on the quartet of light labels.
"""
from functools import cache
from itertools import combinations, product
from math import comb
import json
from pathlib import Path

LIGHT_PAIRS = tuple(combinations(range(4), 2))
LIGHT_TRIPLES = tuple(combinations(range(4), 3))
LEGAL = (0, 2, 3)


def census(h, heavy_bits, keep_first=False):
    vertices = tuple(range(h))
    pairs = tuple(combinations(vertices, 2))
    triples = tuple(combinations(vertices, 3))
    def bit(mask,i):
        return (mask >> i) & 1
    def partmask(small, large):
        return sum(1 << i for i, s in enumerate(small) if set(s) <= set(large))
    for q in combinations(vertices, 4):
        assert (heavy_bits & partmask(triples,q)).bit_count() in LEGAL
    pm = [partmask(pairs,t) for t in triples]
    profiles = [p for p in range(1 << len(pairs))
                if all(bit(heavy_bits,i) + (p & mask).bit_count() in LEGAL
                       for i,mask in enumerate(pm))]
    @cache
    def pairrows(a,b):
        possible = []
        for m in range(1 << h):
            if all(bit(a,i) + bit(b,i) + bit(m,u) + bit(m,v) in LEGAL
                   for i,(u,v) in enumerate(pairs)):
                possible.append(m)
        return possible
    @cache
    def inner(abc):
        return tuple(k for k in (0, 1) if all(k + sum(bit(m,i) for m in abc) in LEGAL for i in vertices))
    lp = [[LIGHT_PAIRS.index(p) for p in combinations(t,2)] for t in LIGHT_TRIPLES]
    counts = dict(tested=0,clean=0,incompatible_pairs=0,no_clean_or_single_completion=0,obstructed=0)
    first = None
    for p in combinations(profiles,4):
        counts['tested'] += 1
        allowed = [pairrows(p[i],p[j]) for i,j in LIGHT_PAIRS]
        if not all(allowed):
            counts['incompatible_pairs'] += 1
            continue
        bad = None
        for middle in product(*allowed):
            inner_options = [inner(tuple(sorted(middle[j] for j in indices))) for indices in lp]
            if not all(inner_options):
                continue
            small = sum(opts[0] for opts in inner_options)
            large = sum(opts[-1] for opts in inner_options)
            if any(small <= k <= large for k in LEGAL):
                counts['clean'] += 1
                break
            if small <= 1 <= large and bad is None:
                bad = (middle, next(x for x in product(*inner_options) if sum(x)==1))
        else:
            if bad is None:
                counts['no_clean_or_single_completion'] += 1
            else:
                counts['obstructed'] += 1
                if first is None:
                    first = dict(h=h,heavy_bits=heavy_bits,profiles=p,middle=bad[0],inner=bad[1])
                    if keep_first:
                        return counts, first
    assert counts['tested'] == comb(len(profiles),4)
    assert counts['tested'] == sum(v for k,v in counts.items() if k!='tested')
    return counts, first


if __name__ == '__main__':
    allrows = []
    for h,representatives in [(2,[0]), (3,[0,1]), (4,[0,3,7])]:
        for b in representatives:
            counts, first = census(h,b)
            assert first is None and counts['obstructed'] == 0
            allrows.append(dict(heavy=h,heavy_bits=b,counts=counts,first=first))
            print(allrows[-1],flush=True)
    Path(__file__).with_suffix('.json').write_text(json.dumps(allrows,indent=2)+'\n')
