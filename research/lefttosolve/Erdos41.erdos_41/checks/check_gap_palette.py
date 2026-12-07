"""Exact erasure and collision checks for the arithmetic graph of positive gaps."""
from itertools import combinations, combinations_with_replacement, product
from math import comb
import json


def first_greedy_sites(count):
    sites = [0]
    candidate = 1
    while len(sites) < count:
        trial = sites + [candidate]
        sums = [sum(t) for t in combinations_with_replacement(trial, 3)]
        if len(set(sums)) == len(sums):
            sites = trial
        candidate += 1
    return sites


def erasures(size, colours):
    groups = 1 << colours
    quotient, remainder = divmod(size, groups)
    return groups * comb(quotient, 2) + remainder * quotient


def test_partial_colourings(parent, ranks, k):
    sites = [parent[i] for i in ranks]
    arcs = list(combinations(sites, 2))
    labels = [b-a for a, b in arcs]
    assert len(set(labels)) == len(arcs)
    universe = {b-a for a, b in combinations(parent, 2)}
    conflicts = [(i, j) for i, j in combinations(range(len(arcs)), 2)
                 if labels[i] + labels[j] in universe]
    assert len(conflicts) == comb(len(sites), 3)
    target = erasures(len(sites), k)
    minimum = len(arcs)
    all_count = 0
    least = {}
    for colours in product(range(k+1), repeat=len(arcs)):
        dropped = colours.count(0)
        m = sum(colours[i] != 0 and colours[i] == colours[j] for i, j in conflicts)
        assert len(sites) * k * m >= max(0, target-dropped)**2
        if m == 0:
            minimum = min(minimum, dropped)
        least[dropped] = min(least.get(dropped, m), m)
        all_count += 1
    assert minimum == target
    return dict(sites=sites, colours=k, exactMinimumDeletions=minimum,
                colourings=all_count, minimumConflictsByDeletions=least)


def verify_all_masks(n, k):
    """Optimize feasible increasing arcs over all assignments of incoming colour sets."""
    minimum = comb(n, 2)
    for words in product(range(1 << k), repeat=n):
        discard = sum(not (words[j] & ~words[i]) for i, j in combinations(range(n), 2))
        minimum = min(minimum, discard)
    assert minimum == erasures(n, k)
    return dict(sites=n, colours=k, assignments=(1 << k)**n, optimum=minimum)


def test_short_spectrum(parent):
    universe = {b-a for a, b in combinations(parent, 2)}
    checked = 0
    for h in range(1, parent[-1]+1):
        maximum = max(sum(x <= a <= x+h for a in parent) for x in parent)
        bits = (maximum-1).bit_length()
        block = 1 << bits
        colour = {}
        for i, j in combinations(range(len(parent)), 2):
            d = parent[j]-parent[i]
            if d > h:
                continue
            assert j-i < block
            u, v = divmod(i, block), divmod(j, block)
            if u[0] == v[0]:
                colour[d] = (u[1] ^ v[1]).bit_length()-1
            else:
                assert v[0] == u[0]+1
                colour[d] = bits + u[0] % 2
        for x, y in combinations(colour, 2):
            if x+y in universe:
                assert colour[x] != colour[y]
                checked += 1
    return dict(radii=parent[-1], arithmeticalAdjacencies=checked)


if __name__ == '__main__':
    parent = first_greedy_sites(10)
    print(json.dumps(dict(parent=parent,
        partial=[test_partial_colourings(parent, ranks, k) for ranks, k in [
            ([0, 1, 2, 3, 4], 1), ([0, 2, 4, 6, 9], 2), ([1, 3, 5, 8], 3)]],
        masks=[verify_all_masks(n, k) for n, k in [(8, 2), (5, 3), (12, 1)]],
        short=test_short_spectrum(parent)), indent=2))
