#!/usr/bin/env python3
"""Rebuild the rooted Q4 catalog by two Q3 facets and explicit vertical sets."""
from itertools import combinations
import json
from pathlib import Path
import platform


def cube_edges(dimension):
    return [(x, x ^ (1 << i)) for x in range(1 << dimension)
            for i in range(dimension) if not x & (1 << i)]


e3 = cube_edges(3)
e4 = cube_edges(4)
id4 = {e: i for i, e in enumerate(e4)}
faces3 = []
for i, j in combinations(range(3), 2):
    for x in range(8):
        if x & ((1 << i) | (1 << j)):
            continue
        y, z, w = x | (1 << i), x | (1 << j), x | (1 << i) | (1 << j)
        faces3.append(sum(1 << e3.index(e) for e in [(x, y), (x, z), (y, w), (z, w)]))
facets = [mask for mask in range(1 << 12) if all(mask & f != f for f in faces3)]
rooted_facets = [mask for mask in facets if all(mask >> i & 1 for i, e in enumerate(e3) if 0 in e)]
assert len(facets) == 2902
facet_by_size = {k: [mask for mask in facets if mask.bit_count() == k] for k in range(10)}
within = {}
vertical_bits = {}
for selected in range(1, 256, 2):
    within[selected] = sum(1 << i for i, (a, b) in enumerate(e3) if selected >> a & selected >> b & 1)
    vertical_bits[selected] = sum(1 << id4[x, x + 8] for x in range(8) if selected >> x & 1)
lift = [[sum(1 << id4[a + offset, b + offset] for i, (a, b) in enumerate(e3) if h >> i & 1)
         for h in range(4096)] for offset in (0, 8)]
stars = [sum(1 << i for i, e in enumerate(e4) if x in e) for x in range(16)]
eligible = {21: [], 22: []}
largest = 0
for a in rooted_facets:
    for selected, link_edges in within.items():
        partial_size = a.bit_count() + selected.bit_count()
        forbidden_in_b = a & link_edges
        for bsize in range(max(0, 21 - partial_size), 10):
            for b in facet_by_size[bsize]:
                if b & forbidden_in_b:
                    continue
                edges = lift[0][a] | lift[1][b] | vertical_bits[selected]
                largest = max(largest, edges.bit_count())
                degrees = [(edges & star).bit_count() for star in stars]
                if min(degrees) < 2:
                    continue
                small = sum(1 << x for x, degree in enumerate(degrees) if degree == 2)
                eligible[edges.bit_count()].append((edges, small))
assert largest == 22
ordered = sorted(edges for states in eligible.values() for edges, small in states)
assert len(ordered) == len(set(ordered))
checksum = 14695981039346656037
for mask in ordered:
    for byte in mask.to_bytes(4, "little"):
        checksum = ((checksum ^ byte) * 1099511628211) % (1 << 64)
common_masks = {}
pair_counts = {}
for size in (21, 22):
    counts = 0
    common = set()
    for first, low_first in eligible[size]:
        for second, low_second in eligible[22]:
            if low_first & low_second:
                continue
            counts += 1
            common.add(first & second & ~stars[0])
    common_masks[size] = common
    pair_counts[size] = counts
minimum = {k: min((a & b).bit_count() for a in masks for b in common_masks[22])
           for k, masks in common_masks.items()}
result = {
    "rooted_Q4_maximum_edges": largest,
    "eligible_21_edge_fibers": len(eligible[21]),
    "eligible_22_edge_fibers": len(eligible[22]),
    "sorted_eligible_masks_fnv1a64": f"{checksum:x}",
    "compatible_opposite_pairs_21_22": pair_counts[21],
    "compatible_opposite_pairs_22_22": pair_counts[22],
    "distinct_common_masks_21_22": len(common_masks[21]),
    "distinct_common_masks_22_22": len(common_masks[22]),
    "minimum_common_nonroot_edges_21_22_22_22": minimum[21],
    "minimum_common_nonroot_edges_22_22_22_22": minimum[22],
    "labeled_quadruples_covered": (pair_counts[21] + pair_counts[22]) * pair_counts[22],
    "exit_status": 0
}
assert minimum == {21: 1, 22: 2}
primary = json.loads(Path(__file__).with_name("global-q6-rooted-fiber-receipt.json").read_text())
assert result == primary
print(json.dumps({"python": platform.python_version(), "independent_Q3_facets": len(facets),
                  "rooted_Q3_facets": len(rooted_facets), "agreement_with_rank_enumerator": True,
                  "result": result}, indent=2))
