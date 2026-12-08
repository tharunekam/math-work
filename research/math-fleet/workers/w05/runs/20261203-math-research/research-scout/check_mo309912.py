"""Exact rational checks for the private MO 309912 construction.

This checks the explicit data and all supporting functionals.  The manuscript
supplies the geometric argument; this is not a Lean or acceptance certificate.
"""

from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import argparse
import json


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def hadamard(i, j):
    return -1 if (i & j).bit_count() % 2 else 1


def main(export_path=None):
    rotation = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    h = [
        [rotation[i // 4][j // 4] * F(hadamard(i % 4, j % 4), 2)
         for j in range(8)]
        for i in range(8)
    ]
    e = [[F(i == j) for i in range(8)] for j in range(8)]
    columns = [[h[i][j] for i in range(8)] for j in range(8)]
    assert all(dot(columns[i], columns[j]) == (i == j)
               for i in range(8) for j in range(8))
    assert max(abs(a) for row in h for a in row) == F(2, 5)

    vertices, p, q = [], [], []
    for j in range(16):
        unsigned = e[j] if j < 8 else columns[j - 8]
        for sign in (1, -1):
            signed = [sign * a for a in unsigned]
            f = signed if j < 8 else [F(0)] * 8
            g = [F(0)] * 8 if j < 8 else signed
            auxiliary = [F(hadamard(j, a), 4) for a in range(1, 16)]
            v = f + g + auxiliary
            vertices.append(v)
            p.append([x + y for x, y in zip(f, g)])
            q.append([x - y for x, y in zip(f, g)])

    assert len({tuple(v) for v in vertices}) == 32
    assert all(sum(v[i] for v in vertices) == 0 for i in range(31))
    assert all(dot(v, v) == F(31, 16) for v in vertices)
    assert all(dot(vertices[i], vertices[j]) == F(-1, 16)
               for i, j in combinations(range(32), 2))
    assert all(sum(x[i] * x[j] for x in p) == 4 * (i == j)
               for i in range(8) for j in range(8))
    assert all(sum(x[i] * x[j] for x in q) == 4 * (i == j)
               for i in range(8) for j in range(8))
    assert all(sum(x[i] * y[j] for x, y in zip(p, q)) == 0
               for i in range(8) for j in range(8))

    graphs, margins = [], []
    for frame in (p, q):
        assert {tuple(x) for x in frame} == {tuple(x) for x in p}
        assert all(dot(frame[i], frame[j]) < 1
                   for i in range(32) for j in range(32) if i != j)
        edges, frame_margins = set(), []
        for i, j in combinations(range(32), 2):
            x, y = frame[i], frame[j]
            if all(a == -b for a, b in zip(x, y)):
                assert i // 2 == j // 2
                continue
            normal = [a + b for a, b in zip(x, y)]
            values = [dot(normal, z) for z in frame]
            assert values[i] == values[j]
            margin = values[i] - max(values[k] for k in range(32)
                                     if k not in (i, j))
            assert margin > 0
            edges.add((i, j))
            frame_margins.append(margin)
        graphs.append(edges)
        margins.append(min(frame_margins))
    assert graphs[0] == graphs[1]
    assert len(graphs[0]) == 480

    if export_path is not None:
        def integers(matrix, scale):
            result = [[scale * entry for entry in row] for row in matrix]
            assert all(entry.denominator == 1 for row in result for entry in row)
            return [[entry.numerator for entry in row] for row in result]

        vz, pz, qz = integers(vertices, 20), integers(p, 10), integers(q, 10)
        assert all(vz[i][:8] == [a + b for a, b in zip(pz[i], qz[i])]
                   and vz[i][8:16] == [a - b for a, b in zip(pz[i], qz[i])]
                   for i in range(32))
        assert all(dot(vz[i], vz[j]) == (775 if i == j else -25)
                   for i in range(32) for j in range(32))
        witness = {
            "format": "mo309912-integer-witness-v1",
            "status": "exact mathematical data; no Lean compilation",
            "labels": [{"direction": i // 2, "sign": 1 if i % 2 == 0 else -1}
                       for i in range(32)],
            "ambient_dimension": 31,
            "simplex_distance": 40,
            "gram_diagonal": 775,
            "gram_off_diagonal": -25,
            "minimum_frame_support_margin": str(100 * min(margins)),
            "vertices": vz,
            "projection_first_blocks": {"diagonal_space": pz, "antidiagonal_space": qz},
            "missing_edges": [[2 * j, 2 * j + 1] for j in range(16)],
        }
        Path(export_path).write_text(json.dumps(witness, indent=2) + "\n")

    print(json.dumps({
        "arithmetic": "exact fractions",
        "ambient_dimension": 31,
        "vertices": len(vertices),
        "vertex_norm_squared": "31/16",
        "distinct_vertex_inner_product": "-1/16",
        "simplex_edge_length_squared": 4,
        "subspace_dimensions": [8, 8],
        "basis_coherence": "2/5",
        "equal_labelled_edges": len(graphs[0]),
        "missing_antipodal_pairs": 16,
        "minimum_exposure_margins": [str(x) for x in margins],
        "status": "exact-data check; not Lean verified or submitted"
    }, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", help="Write the scaled integer witness as JSON")
    main(parser.parse_args().export)
