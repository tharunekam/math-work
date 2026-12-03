"""Exact labeled five-cycle and disjoint-pair census of the specified witness."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent
WITNESS = HERE.parents[1] / "math_resume_erdos1013/remaining_core/next_step/witness_22.json"
EXPECTED_SHA256 = "2847e56986c36f86cd714001d418fd760db60e472c6e9f04b678bddee306d22b"


def census():
    raw = WITNESS.read_bytes()
    assert sha256(raw).hexdigest() == EXPECTED_SHA256
    source = json.loads(raw)
    n = source["vertices"]
    edges = {tuple(sorted(edge)) for edge in source["edges"]}
    assert n == 22 and len(edges) == len(source["edges"]) == 70
    adjacency = [0] * n
    for u, v in edges:
        assert 0 <= u < v < n
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    assert all(adjacency[u] & adjacency[v] == 0 for u, v in edges)

    cycles = []
    for vertices in combinations(range(n), 5):
        mask = sum(1 << vertex for vertex in vertices)
        if all((mask & adjacency[vertex]).bit_count() == 2 for vertex in vertices):
            cycles.append((vertices, mask))

    overlaps = Counter()
    cross_edge_counts = Counter()
    exterior_sizes = Counter()
    anticomplete_pairs = []
    nearest_example = None
    least_cross_edges = None
    for index, (first, mask) in enumerate(cycles):
        closed_neighborhood = mask
        for vertex in first:
            closed_neighborhood |= adjacency[vertex]
        exterior_sizes[n - closed_neighborhood.bit_count()] += 1

        for second, other in cycles[index + 1:]:
            overlap = (mask & other).bit_count()
            overlaps[overlap] += 1
            if overlap:
                continue
            count = sum((adjacency[vertex] & other).bit_count() for vertex in first)
            cross_edge_counts[count] += 1
            if count == 0:
                anticomplete_pairs.append([first, second])
            if least_cross_edges is None or count < least_cross_edges:
                least_cross_edges = count
                nearest_example = {
                    "first_vertex_set": first,
                    "second_vertex_set": second,
                    "cross_edges": [[u, v] for u in first for v in second if (min(u, v), max(u, v)) in edges],
                }
    assert sum(overlaps.values()) == comb(len(cycles), 2)
    assert overlaps[0] == sum(cross_edge_counts.values())
    assert sum(exterior_sizes.values()) == len(cycles)
    assert nearest_example is None or len(nearest_example["cross_edges"]) == least_cross_edges
    serialized_cycles = json.dumps([c for c, _ in cycles], separators=(",", ":")).encode()
    return {
        "source_sha256": EXPECTED_SHA256,
        "source_vertices": n,
        "source_edges": len(edges),
        "five_vertex_subsets_examined": comb(n, 5),
        "induced_five_cycles": len(cycles),
        "sorted_cycle_sets_compact_json_sha256": sha256(serialized_cycles).hexdigest(),
        "unordered_distinct_cycle_pairs_examined": sum(overlaps.values()),
        "cycle_pairs_by_intersection_size": dict(sorted(overlaps.items())),
        "disjoint_cycle_pairs": overlaps[0],
        "disjoint_pairs_by_cross_edge_count": dict(sorted(cross_edge_counts.items())),
        "cycles_by_number_of_vertices_outside_closed_neighborhood": dict(sorted(exterior_sizes.items())),
        "anticomplete_disjoint_cycle_pairs": anticomplete_pairs,
        "minimum_cross_edges_for_disjoint_cycles": least_cross_edges,
        "minimum_cross_edge_example": nearest_example,
    }


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
