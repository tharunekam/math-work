"""Exhaustive small-graph and odd-cycle checks for minimal-critical-carriers.md."""

from collections import Counter
from itertools import combinations
import json


def submasks(mask):
    part = mask
    while part:
        yield part
        part = (part - 1) & mask


def graph_tables(neighbors):
    n_masks = 1 << len(neighbors)
    adjacent = [0] * n_masks
    alpha = [0] * n_masks
    independent = [True] * n_masks
    for mask in range(1, n_masks):
        single = mask & -mask
        index = single.bit_length() - 1
        left = mask ^ single
        adjacent[mask] = adjacent[left] | neighbors[index]
        alpha[mask] = max(alpha[left], 1 + alpha[left & ~neighbors[index]])
        independent[mask] = independent[left] and not (neighbors[index] & left)
    return adjacent, alpha, independent


def check_graph(neighbors, edges, totals):
    totals["graphs"] += 1
    full = (1 << len(neighbors)) - 1
    adjacent, alpha, independent = graph_tables(neighbors)
    a = alpha[full]
    maxima = [d for d in range(full + 1) if independent[d] and d.bit_count() == a]
    for x, y in edges:
        endpoints = (1 << x) | (1 << y)
        cut = neighbors.copy()
        cut[x] ^= 1 << y
        cut[y] ^= 1 << x
        _, cut_alpha, cut_independent = graph_tables(cut)
        if cut_alpha[full] == a:
            continue
        witnesses = [
            d for d in range(full + 1)
            if cut_independent[d] and d.bit_count() == a + 1
        ]
        for old in maxima:
            for j_set in submasks(old):
                u_set = full & ~(j_set | adjacent[j_set])
                if endpoints & ~u_set:
                    continue
                boundary = full & ~(j_set | u_set)
                z = a - j_set.bit_count()
                k = min((d & boundary).bit_count() for d in witnesses)
                if k == 0:
                    continue
                totals["positive_k_instances"] += 1
                for d in witnesses:
                    chosen = d & boundary
                    if chosen.bit_count() != k:
                        continue
                    totals["minimum_witnesses"] += 1
                    r_set = adjacent[chosen] & j_set
                    u_chosen = u_set & ~adjacent[chosen]
                    l_set = d & u_set
                    h = k - r_set.bit_count()
                    assert alpha[u_chosen] == z - h
                    assert cut_alpha[u_chosen] == z + 1 - h == l_set.bit_count()
                    excess = sum(
                        (neighbors[b] & j_set).bit_count() - 1
                        for b in range(len(neighbors)) if chosen >> b & 1
                    )
                    assert 2 * h >= k - excess
                    for removed in submasks(chosen):
                        remaining = chosen & ~removed
                        released = (r_set & ~adjacent[remaining]).bit_count()
                        u_partial = u_set & ~adjacent[remaining]
                        t_set = u_partial & ~(l_set | adjacent[l_set])
                        bound = removed.bit_count() - 1 - released
                        gain = cut_alpha[u_partial] - cut_alpha[u_chosen]
                        assert 0 <= gain <= bound
                        assert alpha[t_set] <= bound
                        totals["nonempty_releases"] += 1
                        if removed.bit_count() == 1:
                            assert released == gain == 0
                            totals["one_vertex_releases"] += 1


def check_odd_cycles():
    total_edges = 0
    for t in range(4, 51):
        n = 2 * t + 1
        j_set = {0, 2 * t - 2}
        u_set = set(range(2, 2 * t - 3))
        boundary = set(range(n)) - j_set - u_set
        frequency = Counter()
        for i in range(2, 2 * t - 4):
            path = [(i + 1 + k) % n for k in range(n)]
            assert path[-1] == i
            witness = set(path[::2])
            chosen = frozenset(witness & boundary)
            expected = {1, 2 * t} if i % 2 else {2 * t - 3, 2 * t - 1}
            assert chosen == expected
            assert len(witness & u_set) == t - 2
            frequency[chosen] += 1
        assert sorted(frequency.values()) == [t - 3, t - 3]
        total_edges += sum(frequency.values())
    return total_edges


def check_all_mixed_cycles():
    for s in range(1, 51):
        n = 4 * s + 5
        old = set(range(0, n - 1, 2))
        roots = set(range(4, 4 * s + 1, 4))
        boundary = {v + step for v in roots for step in (-1, 1)}
        witness = {0} | set(range(1, n, 2))
        assert not {0, 1} & (roots | boundary)
        assert len(witness) == len(old) + 1
        chosen = witness & boundary
        assert len(chosen) == 2 * s
        for b in chosen:
            neighbors = {(b - 1) % n, (b + 1) % n}
            assert len(neighbors & roots) == len(neighbors & (old - roots)) == 1
    return 50


if __name__ == "__main__":
    totals = Counter()
    for n in range(1, 7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            neighbors = [0] * n
            edges = []
            for i, (x, y) in enumerate(pairs):
                if mask >> i & 1:
                    neighbors[x] |= 1 << y
                    neighbors[y] |= 1 << x
                    edges.append((x, y))
            check_graph(neighbors, edges, totals)
    totals["odd_cycle_residual_edges_t4_to_50"] = check_odd_cycles()
    totals["all_mixed_cycle_families"] = check_all_mixed_cycles()
    print(json.dumps(totals, sort_keys=True))
