#!/usr/bin/env python3
"""Independent finite check of the general star-replacement specification."""

import hashlib
import itertools
import json
from pathlib import Path


def has_c4(edges, vertices):
    for x, y in itertools.combinations(vertices, 2):
        common = sum(
            frozenset((x, z)) in edges and frozenset((y, z)) in edges
            for z in vertices
        )
        if common >= 2:
            return True
    return False


def main():
    vertices = tuple(range(5))
    possible = [frozenset(pair) for pair in itertools.combinations(vertices, 2)]
    graphs_checked = 0
    replacements_checked = 0
    for bits in range(1 << len(possible)):
        graph = {edge for index, edge in enumerate(possible) if bits >> index & 1}
        if has_c4(graph, vertices):
            continue
        graphs_checked += 1
        for center in vertices:
            neighbors = [x for x in vertices if x != center]
            old_degree = sum(center in edge for edge in graph)
            for mask in range(1 << len(neighbors)):
                chosen = {x for i, x in enumerate(neighbors) if mask >> i & 1}
                replacement = {edge for edge in graph if center not in edge}
                replacement |= {frozenset((center, x)) for x in chosen}
                criterion = not any(
                    frozenset((x, z)) in graph and frozenset((y, z)) in graph
                    for x, y in itertools.combinations(chosen, 2)
                    for z in vertices
                    if z != center
                )
                assert criterion == (not has_c4(replacement, vertices))
                assert (len(replacement) <= len(graph)) == (len(chosen) <= old_degree)
                replacements_checked += 1
    source = Path(__file__).with_name("StarReplacement.lean")
    result = {
        "status": "independent_python_crosscheck_passed",
        "lean_checked": False,
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "vertices": 5,
        "all_simple_graphs_enumerated": 1 << len(possible),
        "c4_free_graphs_checked": graphs_checked,
        "star_replacements_checked": replacements_checked,
        "criterion_equivalence_passed": True,
        "edge_count_comparison_equivalence_passed": True,
    }
    source.with_name("star-replacement-crosscheck.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
