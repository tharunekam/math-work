#!/usr/bin/env python3
"""Independent exhaustive check of a regular global optimum obstructing cloning."""
import collections
import itertools
import json
import platform

MISSING = [3, 1, 2, 1, 0, 0, 2, 3, 3, 2, 0, 0, 1, 2, 1, 3]
edges = set()
neighbors = [set() for _ in range(16)]
for x in range(16):
    assert MISSING[x ^ (1 << MISSING[x])] == MISSING[x]
    for i in range(4):
        y = x ^ (1 << i)
        if i != MISSING[x]:
            neighbors[x].add(y)
            edges.add(tuple(sorted((x, y))))
assert len(edges) == 24 and all(len(a) == 3 for a in neighbors)
assert all(len(neighbors[x] & neighbors[y]) <= 1 for x, y in itertools.combinations(range(16), 2))
face_counts = collections.Counter()
for i, j in itertools.combinations(range(4), 2):
    for x in range(16):
        if x & ((1 << i) | (1 << j)):
            continue
        y, z, w = x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j)
        face_counts[sum(e in edges for e in [(x, y), (x, z), (y, w), (z, w)])] += 1
assert face_counts == {3: 24}


def strip(x, coordinate):
    return (x & ((1 << coordinate) - 1)) | ((x >> (coordinate + 1)) << coordinate)


def independence(graph):
    legal = [mask for mask in range(256)
             if all(not ((mask >> a) & 1 and (mask >> b) & 1) for a, b in graph)]
    maximum = max(map(int.bit_count, legal))
    return maximum, min(mask for mask in legal if mask.bit_count() == maximum)


splits = []
for i in range(4):
    facets = []
    for b in (0, 1):
        facets.append({(strip(x, i), strip(y, i)) for x, y in edges
                       if ((x >> i) & 1) == b == ((y >> i) & 1)})
    vertical = {strip(x, i) for x, y in edges if x ^ y == 1 << i}
    intersection = facets[0] & facets[1]
    alphas = [independence(h) for h in facets]
    common_alpha, common_mask = independence(intersection)
    assert all(not (x in vertical and y in vertical) for x, y in intersection)
    assert list(map(len, facets)) == [9, 9]
    assert [a for a, _ in alphas] == [4, 4]
    assert len(vertical) == common_alpha == 6
    splits.append({
        "coordinate": i, "facet_edges": [9, 9],
        "facet_independence_numbers": [a for a, _ in alphas],
        "facet_maximum_independent_set_masks": [m for _, m in alphas],
        "intersection_edges": sorted(intersection),
        "intersection_independence_number": common_alpha,
        "intersection_maximum_independent_set_mask": common_mask,
        "actual_vertical_vertices": sorted(vertical),
        "actual_total_edges": 24,
        "maximum_total_edges_after_either_literal_clone": 22
    })
print(json.dumps({
    "command": "python w33-research/overlap/facet-cloning-verify-q4.py",
    "python": platform.python_version(), "exit_status": 0,
    "dimension": 4, "vertices": 16, "edges": 24,
    "degree_histogram": {3: 16}, "degree_energy": 144,
    "square_face_histogram": dict(face_counts),
    "edge_upper_bound_from_three_edges_per_face": 24,
    "energy_lower_bound_from_degree_sum": 144,
    "independent_set_masks_checked": 4 * 3 * 256,
    "splits": splits,
    "scope": "A finite regular global edge/energy optimum rules out literal edge-preserving facet cloning. No asymptotic obstruction or Lean claim."
}, indent=2))
