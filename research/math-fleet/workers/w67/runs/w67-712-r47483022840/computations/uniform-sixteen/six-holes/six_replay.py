"""Verify the triangle relaxation and rational contraction bounds using Python integers."""
from collections import Counter
import functools
import itertools
import json
import sys
from fractions import Fraction

from five_replay import point_choices, triangle_possible


def histograms():
    def visit(left, low, target_sum, squares, prefix):
        if left == 0:
            if target_sum == squares == 0:
                yield prefix
            return
        for u in range(low, 4):
            if left*u <= target_sum and u*u <= squares:
                yield from visit(left-1, u, target_sum-u, squares-u*u, prefix+(u,))
    result = tuple(visit(16, -3, -5, 15, ()))
    assert len(result) == 9
    return result


@functools.cache
def triple_data(masks):
    holes = tuple(sum(1<<i for i,m in enumerate(masks) if m & (1<<j)) for j in range(6))
    assert len(set(holes)) == 6 and all(h.bit_count() == 3 for h in holes)
    triples = []
    for i,j,k in itertools.combinations(range(16),3):
        m = 1<<i | 1<<j | 1<<k
        if m in holes:
            continue
        exempt = 0
        for h in holes:
            if (m & h).bit_count() == 2:
                exempt |= h & ~m
        triples.append((m,i,j,k,exempt.bit_count()))
    return holes,triples


@functools.cache
def could_be_triangle(hist_indices, types, exempt):
    return any(triangle_possible(PATTERNS[n],types,exempt) for n in hist_indices)


def verify_obstructions(masks, degrees, obstruction):
    holes, triples = triple_data(masks)
    assert set(holes) <= obstruction
    types = tuple((m.bit_count(),b) for m,b in zip(masks,degrees))
    distinct = set(types)
    possible = tuple(n for n,pattern in enumerate(PATTERNS)
                     if all(point_choices(pattern,h,b) for h,b in distinct))
    for m,i,j,k,exempt in triples:
        if m in obstruction:
            continue
        options = tuple(sorted((types[i],types[j],types[k])))
        assert not could_be_triangle(possible,options,exempt), (masks,degrees,m)


def verify_bound(record):
    obs = tuple(record["obstructions"])
    support = sorted({i for m in obs for i in range(16) if m & (1<<i)})
    assert all(m.bit_count()==3 for m in obs) and support==record["support"]
    k = len(support)
    pairs = tuple(itertools.combinations(range(k),2))
    coefficients = {p: Fraction(0) for p in pairs}
    cost = Fraction(0)
    for m, raw_weight in record["subsets"]:
        weight = Fraction(raw_weight)
        assert weight > 0 and 0 < m < 1<<k
        original = sum(1<<v for j,v in enumerate(support) if m & (1<<j))
        assert all(original & h != h for h in obs)
        cost += weight * (m.bit_count()-1)
        for i,j in pairs:
            if m & (1<<i) and m & (1<<j):
                coefficients[i,j] += weight
    # Top up deficient coefficients with a multiple of the simple-pair bound x≤1.
    cost += sum(max(0,1-c) for c in coefficients.values())
    assert cost == Fraction(record["bound"]) and cost < 13+k, (obs,cost)
    return obs


if __name__ == '__main__':
    PATTERNS = histograms()
    with open(sys.argv[1]) as stream:
        certificates = {verify_bound(record) for record in json.load(stream)}
    seen = set()
    total = 0
    sizes = Counter()
    for line in sys.stdin:
        values = tuple(map(int,line.split()))
        masks,degrees,obs = values[:16],values[16:32],values[32:]
        assert obs in certificates
        verify_obstructions(masks,degrees,set(obs))
        seen.add(obs)
        sizes[len(obs)] += 1
        assert 15+len(obs)<29
        total += 1
    assert total==2049 and seen==certificates and len(seen)==39
    assert sizes == {6:2017, 8:18, 9:12, 12:2}
    print(f"Direct forest edge bounds: {dict(sorted(sizes.items()))}")
    print(f"Verified all {total} triangle records and all {len(seen)} exact rational obstructions.")
