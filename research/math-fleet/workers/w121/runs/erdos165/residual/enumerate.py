"""Audit the independent-extension identities on every labelled triangle-free graph up to n=7."""
from collections import Counter
from itertools import combinations
from math import comb
import json


def triangle_free_graphs(n):
    neighbors = [0] * n
    edges = list(combinations(range(n), 2))

    def extend(pos):
        if pos == len(edges):
            yield neighbors
            return
        u, v = edges[pos]
        yield from extend(pos + 1)
        if neighbors[u] & neighbors[v]:
            return
        neighbors[u] ^= 1 << v
        neighbors[v] ^= 1 << u
        yield from extend(pos + 1)
        neighbors[u] ^= 1 << v
        neighbors[v] ^= 1 << u

    yield from extend(0)


def check(neighbors, audit):
    n = len(neighbors)
    full = (1 << n) - 1
    independence = [0] * (1 << n)
    isets = [0] * (n + 2)
    extension_sum = [0] * (n + 1)
    blocked_by_size = [0] * (1 << n)
    largest = [0] * (n + 1)
    for mask in range(1 << n):
        if mask:
            bit = mask & -mask
            v = bit.bit_length() - 1
            rest = mask ^ bit
            independence[mask] = max(independence[rest], 1 + independence[rest & ~neighbors[v]])
            blocked_by_size[mask] = blocked_by_size[rest] | bit | neighbors[v]
        size = mask.bit_count()
        largest[independence[mask]] = max(size, largest[independence[mask]])
        if independence[mask] == size:
            isets[size] += 1
            extension_sum[size] += (full & ~blocked_by_size[mask]).bit_count()
    for size in range(n + 1):
        assert extension_sum[size] == (size + 1) * isets[size + 1]
    audit['graphs'] += 1
    alpha = independence[full]
    if alpha < 2:
        return
    # k=alpha+1, t=k-2. This is the smallest valid threshold for this graph.
    threshold = 1 + max(largest[:alpha - 1])
    degrees = [row.bit_count() for row in neighbors]
    edges = sum(degrees) // 2
    nonedges = comb(n, 2) - edges
    codegrees = 0
    degree_total = 0
    for u, v in combinations(range(n), 2):
        if neighbors[u] & (1 << v):
            continue
        common = (neighbors[u] & neighbors[v]).bit_count()
        assert n + common < threshold + 2 + degrees[u] + degrees[v]
        codegrees += common
        degree_total += degrees[u] + degrees[v]
    assert codegrees == sum(comb(d, 2) for d in degrees)
    assert degree_total == sum(d * (n - 1 - d) for d in degrees)
    slack = degree_total - ((n - threshold - 1) * nonedges + codegrees)
    assert slack >= 0
    audit['nonedge_constraints'] += nonedges
    audit['sharp_aggregate_graphs'] += int(slack == 0)


if __name__ == '__main__':
    reports = {}
    for n in range(8):
        counts = Counter()
        for neighbors in triangle_free_graphs(n):
            check(neighbors, counts)
        reports[n] = dict(counts)
    print(json.dumps(reports, indent=2))
