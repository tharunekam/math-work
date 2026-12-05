"""Enumerate order-ten triple packings up to relabeling with pynauty 2.8.8.1."""
import argparse
from itertools import combinations
import json
from pathlib import Path

import pynauty

POINTS = 10
TRIPLES = list(combinations(range(POINTS), 3))
PAIRS = list(combinations(range(POINTS), 2))
PAIR_MASKS = [sum(1 << PAIRS.index(p) for p in combinations(t, 2)) for t in TRIPLES]


def isomorphism_key(blocks):
    adjacency = {i: [] for i in range(POINTS + len(blocks))}
    for vertex, triple in enumerate(blocks, POINTS):
        for point in TRIPLES[triple]:
            adjacency[vertex].append(point)
            adjacency[point].append(vertex)
    parts = [set(range(POINTS)), set(range(POINTS, POINTS + len(blocks)))]
    graph = pynauty.Graph(len(adjacency), adjacency_dict=adjacency, vertex_coloring=parts)
    return pynauty.certificate(graph)


def enumerate_representatives():
    level = [((), 0)]
    representatives = []
    while level:
        next_level = {}
        for blocks, used in level:
            representatives.append(sorted(blocks))
            for index, pairs in enumerate(PAIR_MASKS):
                if not used & pairs:
                    extension = blocks + (index,)
                    next_level.setdefault(isomorphism_key(extension), (extension, used | pairs))
        level = list(next_level.values())
    return {"n": POINTS, "triples": TRIPLES, "representatives": representatives}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    result = enumerate_representatives()
    args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
