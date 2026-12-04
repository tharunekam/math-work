#!/usr/bin/env python3
"""Exact finite checks for the global-anchor exchange research note.

Uses only Python integers. This is not a Lean certificate or a proof of Erdos159.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import argparse
import hashlib
import json
import platform
import time


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def independent(adj, mask):
    return all(not (adj[v] & mask) for v in members(mask))


def four_cycle_free(adj):
    return all((adj[u] & adj[v]).bit_count() <= 1
               for u in range(len(adj)) for v in range(u))


def maximum_sets(adj):
    best = -1
    sets = []
    for mask in range(1 << len(adj)):
        size = mask.bit_count()
        if size >= best and independent(adj, mask):
            if size > best:
                best, sets = size, []
            sets.append(mask)
    return best, sets


def check_anchor_capacities(adj, anchors, stats):
    a = anchors.bit_count()
    outside = ((1 << len(adj)) - 1) ^ anchors
    supports = {v: adj[v] & anchors for v in members(outside)}
    assert all(supports.values())  # anchors is maximum, hence maximal
    assert sum(s.bit_count() * (s.bit_count() - 1)
               for s in supports.values()) <= a * (a - 1)
    triangle_free = all(not (adj[u] & adj[v])
                        for u in range(len(adj)) for v in members(adj[u]))
    outside_edges = [(u, v) for u in members(outside)
                     for v in members(adj[u] & outside) if u < v]
    for b, q in [(1, 2), (1, 3), (2, 3)]:
        left = sum(b ** s.bit_count() * q ** (a - s.bit_count())
                   for s in supports.values())
        left -= sum(b ** (supports[u] | supports[v]).bit_count()
                    * q ** (a - (supports[u] | supports[v]).bit_count())
                    for u, v in outside_edges)
        assert left <= a * b * q ** (a - 1)
        stats['polynomial_checks'] += 1
    def choose(n, k):
        return comb(n, k) if 0 <= k <= n else 0
    for r in range(1, a + 1):
        stratum = {v for v, s in supports.items() if s.bit_count() == r}
        m = len(stratum)
        edges = [(u, v) for u, v in outside_edges if u in stratum and v in stratum]
        disjoint = sum(not (supports[u] & supports[v]) for u, v in edges)
        shared = len(edges) - disjoint
        for t in range(a + 1):
            left = (m * choose(a - r, t - r)
                    - disjoint * choose(a - 2 * r, t - 2 * r)
                    - shared * choose(a - 2 * r + 1, t - 2 * r + 1))
            assert left <= t * choose(a, t)
            stats['finite_stratum_checks'] += 1
        assert m ** (r + 1) <= (r + 1) ** (r + 1) * (4 * a) ** (2 * r)
        if triangle_free:
            assert m ** (r + 1) <= (4 * a) ** (2 * r)
        stats['power_bound_checks'] += 1
    for v in members(outside):
        weighted = sum(supports[w].bit_count()
                       for w in members(adj[v] & outside))
        assert weighted <= a - (supports[v].bit_count() if triangle_free else 0)
    subset = anchors
    while True:
        t = subset.bit_count()
        eligible = {v: s for v, s in supports.items() if not (s & ~subset)}
        eligible_edges = sum(u in eligible and v in eligible for u, v in outside_edges)
        assert len(eligible) - eligible_edges <= t
        for r in range(2, len(adj) + 2):
            low = {v: s for v, s in eligible.items() if s.bit_count() < r}
            high = {v: s for v, s in eligible.items() if s.bit_count() >= r}
            capacity = 0
            for anchor in members(subset):
                low_cost = sum(s.bit_count() - 1 for s in low.values()
                               if (s >> anchor) & 1)
                assert low_cost <= t - 1
                capacity += (t - 1 - low_cost) // (r - 1)
            high_incidence = sum(s.bit_count() for s in high.values())
            assert high_incidence <= capacity
            if t < r * r:
                assert len(high) <= t
                deficit = sum((s.bit_count() + 1) * (r - s.bit_count())
                              for s in low.values())
                excess = sum(s.bit_count() - r for s in high.values())
                assert r * (len(eligible) - t) <= deficit - excess
            stats['stratified_checks'] += 1
        stats['anchor_subsets'] += 1
        if subset == 0:
            break
        subset = (subset - 1) & anchors


def exhaustive_small(max_n):
    stats = {'max_n': max_n, 'labelled_graphs': 0, 'c4_free_graphs': 0,
             'maximum_anchor_sets': 0, 'anchor_subsets': 0,
             'stratified_checks': 0, 'polynomial_checks': 0,
             'finite_stratum_checks': 0, 'power_bound_checks': 0, 'orders': []}
    for n in range(1, max_n + 1):
        pairs = list(combinations(range(n), 2))
        count = 0
        for edge_mask in range(1 << len(pairs)):
            stats['labelled_graphs'] += 1
            adj = [0] * n
            for i in members(edge_mask):
                u, v = pairs[i]
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            if not four_cycle_free(adj):
                continue
            count += 1
            alpha, anchors = maximum_sets(adj)
            for anchor_set in anchors:
                check_anchor_capacities(adj, anchor_set, stats)
            stats['maximum_anchor_sets'] += len(anchors)
        stats['orders'].append({'n': n, 'c4_free': count})
        stats['c4_free_graphs'] += count
    return stats


def affine_blocks(p, punctured=False):
    points = [(x, y) for x in range(p) for y in range(p)
              if not punctured or (x, y) != (0, 0)]
    index = {x: i for i, x in enumerate(points)}
    blocks = []
    for slope in range(p):
        for intercept in range(p):
            if punctured and intercept == 0:
                continue
            blocks.append(sum(1 << index[(x, (slope * x + intercept) % p)]
                              for x in range(p)))
    for x in range(p):
        if not punctured or x != 0:
            blocks.append(sum(1 << index[(x, y)] for y in range(p)))
    assert all(b.bit_count() == p for b in blocks)
    assert all((b & c).bit_count() <= 1 for b, c in combinations(blocks, 2))
    adj = [0] * (len(points) + len(blocks))
    for j, block in enumerate(blocks, len(points)):
        for i in members(block):
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    assert four_cycle_free(adj)
    reach, old = 1, 0
    while reach != old:
        old = reach
        for v in members(old):
            reach |= adj[v]
    assert reach.bit_count() == len(adj)
    result = {'p': p, 'punctured': punctured, 'points': len(points),
              'blocks': len(blocks), 'degree_values': sorted({a.bit_count() for a in adj}),
              'connected': True, 'four_cycle_free': True}
    if p <= 3:
        alpha, sets = maximum_sets(adj)
        result.update(alpha=alpha, maximum_set_count=len(sets))
        assert alpha == max(len(points), len(blocks))
        if punctured:
            assert len(sets) == 2
    return result


def hoffman_singleton_certificate():
    adj = [0] * 50
    def edge(u, v):
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    for i in range(5):
        for j in range(5):
            edge(5 * i + j, 5 * i + (j + 1) % 5)
            edge(25 + 5 * i + j, 25 + 5 * i + (j + 2) % 5)
            for k in range(5):
                edge(5 * i + j, 25 + 5 * k + (i * k + j) % 5)
    assert all(a.bit_count() == 7 for a in adj)
    assert all((adj[u] & adj[v]).bit_count() == (0 if (adj[u] >> v) & 1 else 1)
               for u in range(50) for v in range(u))
    witness = [0, 2, 5, 7, 11, 13, 15, 18, 21, 23, 29, 34, 38, 41, 48]
    anchors = sum(1 << v for v in witness)
    assert independent(adj, anchors)
    assert all((adj[v] & anchors).bit_count() == 3
               for v in range(50) if not (anchors >> v) & 1)
    # The note proves a^2 + 5a <= 300 for every nonempty independent set.
    assert all(a * a + 5 * a > 300 for a in range(16, 51))
    return {'n': 50, 'edges': 175, 'degree': 7, 'adjacent_codegree': 0,
            'nonadjacent_codegree': 1, 'independent_witness': witness,
            'witness_size': 15, 'outside_anchor_degrees': [3],
            'upper_bound': 'Hand proof: a^2 + 5a <= 300 implies a <= 15',
            'all_maximum_sets': 'Hand proof: equality forces every outside anchor degree to be 3'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-n', type=int, default=6)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    started = time.monotonic()
    receipt = {'status': 'passed', 'verification_level': 'Python exact finite checks; not Lean',
               'python': platform.python_version(),
               'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               'small_graphs': exhaustive_small(args.max_n),
               'affine_planes': [affine_blocks(p, punctured)
                                 for p in (2, 3, 5, 7, 11) for punctured in (False, True)],
               'hoffman_singleton': hoffman_singleton_certificate()}
    receipt['elapsed_seconds'] = round(time.monotonic() - started, 3)
    text = json.dumps(receipt, indent=2) + '\n'
    if args.output:
        args.output.write_text(text)
    print(text, end='')


if __name__ == '__main__':
    main()
