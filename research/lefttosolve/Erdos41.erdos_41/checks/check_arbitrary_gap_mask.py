"""Exact certificate checks for an arbitrary subset of a finite ordinary B3 gap set."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import lcm
from pathlib import Path
import json
import random

from check_full_gap_turan import greedy
from check_pair_sum_extraction import sites


def star_packing(edges):
    stars = []
    remaining = set(edges)
    while remaining:
        into = defaultdict(set)
        out = defaultdict(set)
        for x, y in remaining:
            into[y].add(x)
            out[x].add(y)
        vertices = sorted(set(into) | set(out))
        center = max(vertices, key=lambda x: len(into[x]) + len(out[x]))
        leaves = max((into[center], out[center]), key=len)
        deleted = leaves | {center}
        old_size = len(remaining)
        remaining = {(x, y) for x, y in remaining if x not in deleted and y not in deleted}
        assert old_size - len(remaining) <= 4 * len(leaves)**2
        stars.append((center, sorted(leaves)))
    all_vertices = [x for c, group in stars for x in [c, *group]]
    assert len(all_vertices) == len(set(all_vertices))
    return stars


def leaf_polynomial(groups):
    M = max(map(len, groups))
    den = lcm(*(M*M + (len(g)-2)**2 for g in groups))
    real = Counter({0: -M*den})
    imag = Counter()
    for group in groups:
        t = len(group)-2
        scale = den // (M*M+t*t)
        for x in group:
            for y in group:
                if x != y:
                    real[x-y] += M*t*scale
                    imag[x-y] += M*M*scale
    poly = Counter()
    for x in real:
        for y in real:
            poly[x+y] += real[x]*real[y] + imag[x]*imag[y]
    return poly


def verify(row, T):
    native = {y-x: (x, y) for x, y in combinations(row, 2)}
    stars = star_packing([native[d] for d in T])
    matching = [abs(c-g[0]) for c, g in stars if len(g) == 1]
    groups = [g for c, g in stars if len(g) >= 2]
    p = len(matching)
    S = sum(len(g)*(len(g)-1) for g in groups)
    assert len(T) <= 4*p + 8*S
    if p and (not groups or 12*p >= S):
        poly = Counter(x-y for x in matching for y in matching)
        case = 'matching'
    else:
        poly = leaf_polynomial(groups)
        case = 'leaves'
    ratio = Fraction(sum(poly.values()), poly[0])
    assert ratio * 192 >= len(T)
    assert min(poly.values()) >= 0 and all(poly[d] == poly[-d] == 0 for d in native)
    support = {d for d, v in poly.items() if v}
    D = {x-y for x in T for y in T}
    # Test membership of the individual nonzero coefficients, without forming the full sumset.
    assert all(any(d-x in D for x in D) for d in support)
    assert max(map(abs, support)) <= 2*(max(T)-min(T))
    return case, ratio


def main():
    rng = random.Random(41)
    reports = []
    for name, row in [('greedy12', greedy(12)), ('moment13', sites(13)), ('moment23', sites(23))]:
        triples = list(map(sum, combinations_with_replacement(row, 3)))
        assert len(triples) == len(set(triples))
        gaps = sorted(y-x for x, y in combinations(row, 2))
        masks = [('all', gaps), ('star', [x-row[0] for x in row[1:]]),
                 ('matching', [y-x for x, y in zip(row[::2], row[1::2])])]
        for _ in range(32):
            masks.append(('scattered', rng.sample(gaps, rng.randint(1, len(gaps)))))
            i = rng.randrange(len(gaps))
            j = rng.randrange(i+1, len(gaps)+1)
            masks.append(('translated', gaps[i:j]))
        runs = []
        for kind, T in masks:
            case, ratio = verify(row, T)
            runs.append((kind, len(T), min(T), max(T), case, str(ratio)))
        reports.append(dict(row=name, sites=len(row), native_gaps=len(gaps), checked_masks=runs))
    path = Path(__file__).with_name('arbitrary-gap-mask-checks.json')
    path.write_text(json.dumps(reports, separators=(',', ':'))+'\n')
    print('mask count', sum(len(r['checked_masks']) for r in reports))
    print('branches', Counter(v[4] for r in reports for v in r['checked_masks']))


if __name__ == '__main__':
    main()
