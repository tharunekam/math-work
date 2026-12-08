"""Check the 24-vertex witness over integers and write its full certificate to stdout."""

from itertools import combinations
import json


def dot(left, right):
    return sum(x * y for x, y in zip(left, right, strict=True))


def ambient_dot(left, right):
    # The last eleven stored integer coordinates denote multiples of sqrt(3).
    return dot(left[:12], right[:12]) + 3 * dot(left[12:], right[12:])


def add(left, right):
    return [x + y for x, y in zip(left, right, strict=True)]


def scale(factor, vector):
    return [factor * x for x in vector]


def sub(left, right):
    return add(left, scale(-1, right))


def build_data():
    residues = {1, 3, 4, 5, 9}
    tail_rows = [[1] * 11]
    for row in range(11):
        tail_rows.append([1 if (col - row) % 11 in residues else -1 for col in range(11)])
    hadamard = [[1] + row for row in tail_rows]

    rotation = [[20, -21], [21, 20]]
    second_basis = [
        [rotation[i // 3][j // 3] * (2 - 3 * (i % 3 == j % 3)) for j in range(6)]
        for i in range(6)
    ]
    unsigned = [[87 * (i == j) for i in range(6)] for j in range(6)]
    unsigned.extend([second_basis[i][j] for i in range(6)] for j in range(6))

    labels = [[j, sign] for j in range(12) for sign in (1, -1)]
    p_rows = [scale(sign, unsigned[j]) for j, sign in labels]
    q_rows = [scale(1 if j < 6 else -1, p) for (j, _), p in zip(labels, p_rows)]
    ambient = [
        add(p, q) + sub(p, q) + scale(29, tail_rows[j])
        for (j, _), p, q in zip(labels, p_rows, q_rows)
    ]
    return {
        "label_order": labels,
        "H12": hadamard,
        "w": tail_rows,
        "H6_numerator_by_rows": second_basis,
        "p_by_label": p_rows,
        "q_by_label": q_rows,
        "ambient_rows_last_11_coordinates_in_units_of_sqrt3": ambient,
    }


def analyze_frame(frame, labels):
    gram = [[dot(x, y) for y in frame] for x in frame]
    edges = set()
    missing = set()
    margins = []
    for i, row in enumerate(gram):
        assert row[i] == 7569
        assert all(value <= 3654 for k, value in enumerate(row) if k != i)
    for i, j in combinations(range(24), 2):
        if labels[i][0] == labels[j][0]:
            assert frame[i] == scale(-1, frame[j])
            missing.add((i, j))
            continue
        endpoint_score = gram[i][i] + gram[j][i]
        assert endpoint_score == gram[i][j] + gram[j][j]
        outsider_max = max(
            gram[i][k] + gram[j][k] for k in range(24) if k != i and k != j
        )
        margin = endpoint_score - outsider_max
        assert margin >= 261
        edges.add((i, j))
        margins.append(margin)
    # These twelve points alone span a cross-polytope enclosing the origin.
    assert {tuple(x) for x in frame[:12]} == {
        tuple(sign * 87 * (i == j) for i in range(6))
        for j in range(6) for sign in (1, -1)
    }
    return edges, missing, min(margins)


def diagonal(vector, epsilon):
    return vector + scale(epsilon, vector) + [0] * 11


def check(data):
    labels = data["label_order"]
    p_rows = data["p_by_label"]
    q_rows = data["q_by_label"]
    ambient = data["ambient_rows_last_11_coordinates_in_units_of_sqrt3"]
    hadamard = data["H12"]
    assert all(dot(x, y) == 12 * (i == j)
               for i, x in enumerate(hadamard) for j, y in enumerate(hadamard))
    assert all(ambient_dot(x, y) == (58029 if i == j else -2523)
               for i, x in enumerate(ambient) for j, y in enumerate(ambient))
    for i, j in combinations(range(24), 2):
        diff = sub(ambient[i], ambient[j])
        assert ambient_dot(diff, diff) == 348**2

    basis = [[int(i == j) for i in range(6)] for j in range(6)]
    plus = [diagonal(x, 1) for x in basis]
    minus = [diagonal(x, -1) for x in basis]
    assert all(ambient_dot(x, y) == 0 for x in plus for y in minus)
    for epsilon, normals, frame in ((1, plus, p_rows), (-1, minus, q_rows)):
        assert all(ambient_dot(x, y) == 2 * (i == j)
                   for i, x in enumerate(normals) for j, y in enumerate(normals))
        for v, x in zip(ambient, frame):
            residual = sub(v, diagonal(x, epsilon))
            assert all(ambient_dot(residual, normal) == 0 for normal in normals)

    ep, mp, margin_p = analyze_frame(p_rows, labels)
    eq, mq, margin_q = analyze_frame(q_rows, labels)
    assert ep == eq and mp == mq and len(ep) == 264 and len(mp) == 12
    assert margin_p == margin_q == 261
    return {
        "arithmetic": "integer dot products with weight 3 on the final eleven coordinates",
        "ambient_dimension": 23,
        "simplex_vertices": 24,
        "ambient_gram_diagonal": 58029,
        "ambient_gram_off_diagonal": -2523,
        "pairwise_distance": 348,
        "subspace_dimensions": [6, 6],
        "equal_labelled_edges": len(ep),
        "possible_edges": 276,
        "missing_label_pairs": [list(pair) for pair in sorted(mp)],
        "minimum_edge_support_margins": [margin_p, margin_q],
        "status": "exact witness arithmetic; Lean and upstream review pending",
    }


if __name__ == "__main__":
    data = build_data()
    print(json.dumps({"verification": check(data), "data": data}, indent=2))
