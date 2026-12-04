#!/usr/bin/env python3
"""Cross-check the explicit Lean graph; this does not replace kernel checking."""

import hashlib
import itertools
import json
from pathlib import Path
import re


def main():
    source = Path(__file__).with_name("GraphWitness6.lean")
    raw = source.read_bytes()
    text = raw.decode()
    block = text.split("def outgoingMasks : List Nat :=", 1)[1].split(
        "def vertexCode", 1
    )[0]
    masks = [int(value) for value in re.findall(r"\d+", block)]
    assert len(masks) == 64
    vertices = list(itertools.product([False, True], repeat=6))

    def vertex_code(v):
        return sum(1 << i for i, bit in enumerate(v) if bit)

    def flip(v, i):
        return v[:i] + (not v[i],) + v[i + 1 :]

    def increasing_edge(v, w):
        return any(
            not v[i] and w == flip(v, i) and (masks[vertex_code(v)] >> i) & 1
            for i in range(6)
        )

    def adjacent(v, w):
        return increasing_edge(v, w) or increasing_edge(w, v)

    directed_faces = sum(
        adjacent(v, flip(v, i))
        and adjacent(flip(v, i), flip(flip(v, i), j))
        and adjacent(flip(flip(v, i), j), flip(v, j))
        and adjacent(flip(v, j), v)
        for v in vertices
        for i in range(6)
        for j in range(6)
        if i != j
    )
    edge_count = sum(
        adjacent(v, w)
        for index, v in enumerate(vertices)
        for w in vertices[index + 1 :]
    )
    assert all(
        sum(a != b for a, b in zip(v, w)) == 1
        for v in vertices
        for w in vertices
        if adjacent(v, w)
    )

    paths = []
    orders_checked = 0
    for order in itertools.permutations(range(6)):
        orders_checked += 1
        v = (False,) * 6
        trajectory = [v]
        valid = True
        for i in order:
            w = flip(v, i)
            valid &= adjacent(v, w)
            trajectory.append(w)
            v = w
        if valid:
            paths.append(trajectory)
    distinct_supports = len(set(map(tuple, paths)))
    all_simple_length6 = all(
        len(path) == 7
        and len(set(path)) == 7
        and path[0] == (False,) * 6
        and path[-1] == (True,) * 6
        for path in paths
    )
    assert directed_faces == 0
    assert edge_count == 118
    assert len(paths) == distinct_supports == 73
    assert orders_checked == 720
    assert all_simple_length6
    result = {
        "status": "independent_python_crosscheck_passed",
        "lean_checked": False,
        "graph_source_sha256": hashlib.sha256(raw).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "invocation": "python3 lean-env/graph-bridge/verify_graph_certificate.py",
        "coordinate_squares": directed_faces,
        "graph_edges": edge_count,
        "distinct_antipodal_path_supports": distinct_supports,
        "all_paths_simple_length6": all_simple_length6,
        "coordinate_orders_checked": orders_checked,
    }
    source.with_name("crosscheck.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
