"""Check rational LP certificates for all 21 two-direction moves using only integers."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path


MASKS = (
    0xb67bebe17ebeb16b, 0xe31dbebb27d7e73d, 0x9edb7977eb6b7bd6,
    0xf7f6673cd764edfb, 0xe51b69cdda9627ce, 0x98f7ebdef93cfb9b,
    0xb669799669969669,
)
EDGE_WEIGHT = 2048  # Variable corner count is at most 128*10 + 128 = 1408.
SCORE_WEIGHT = 129  # A pair move changes at most 128 edges.


def reconstruct():
    edges = []
    kept = set()
    for direction, mask in enumerate(MASKS):
        bit = 1 << direction
        layer = [(v, v | bit) for v in range(128) if not v & bit]
        edges.extend(layer)
        kept.update(edge for position, edge in enumerate(layer) if (mask >> position) & 1)

    faces = []
    types = Counter()
    for i, j in combinations(range(7), 2):
        for v in range(128):
            if v & ((1 << i) | (1 << j)):
                continue
            u, w = v | (1 << i), v | (1 << j)
            z = u | w
            face = ((v, u), (w, z), (v, w), (u, z))
            faces.append(face)
            a = sum(edge in kept for edge in face[:2])
            b = sum(edge in kept for edge in face[2:])
            types[tuple(sorted((a, b)))] += 1
    assert len(kept) == 286
    assert types == {(1, 2): 474, (0, 1): 98, (1, 1): 98, (0, 0): 2}
    degrees = Counter(v for edge in kept for v in edge)
    assert sum((2 * degrees[v] - 7) ** 2 for v in range(128)) == 912
    return edges, kept, faces


def pair_model(edges, kept, faces, i, j):
    free = [edge for edge in edges if edge[0] ^ edge[1] in (1 << i, 1 << j)]
    assert len(free) == 128
    index = {edge: t for t, edge in enumerate(free)}
    fixed = kept.difference(free)
    rows = []
    for face in faces:
        variables = [index[edge] for edge in face if edge in index]
        cap = 3 - sum(edge in fixed for edge in face)
        if len(variables) > cap:
            rows.append(([(t, 1) for t in variables], cap))

    # For each vertex v, y_v is the product of its two free incidences in an
    # integral completion. That choice always satisfies x_r + x_s - y_v <= 1.
    incidence = [[] for v in range(128)]
    for t, edge in enumerate(free):
        for v in edge:
            incidence[v].append(t)
    for v, (r, s) in enumerate(incidence):
        rows.append(([(r, 1), (s, 1), (128 + v, -1)], 1))

    # Every variable lies in [0,1]. Under the integral choice of y, this
    # objective is EDGE_WEIGHT * number of free kept edges - variable corners.
    fixed_degree = Counter(v for edge in fixed for v in edge)
    point = [int(edge in kept) for edge in free]
    # Reward Hamming distance from this point as the third objective. A
    # zero-distance optimum rules out other equal-edge, equal-corner optima.
    # The constant number of kept free edges in the Hamming distance cancels.
    score = [
        SCORE_WEIGHT * (EDGE_WEIGHT - fixed_degree[u] - fixed_degree[v]) + 1 - 2 * x
        for (u, v), x in zip(free, point)
    ] + [-SCORE_WEIGHT] * 128
    point.extend(point[r] * point[s] for r, s in incidence)
    assert all(sum(a * point[t] for t, a in row) <= rhs for row, rhs in rows)
    objective = sum(c * x for c, x in zip(score, point))
    return rows, score, objective


def verify():
    certificates = json.loads(Path(__file__).with_name('q7_pair_duals.json').read_text())
    edges, kept, faces = reconstruct()
    pairs = list(combinations(range(7), 2))
    assert len(certificates) == len(pairs)
    for (i, j), cert in zip(pairs, certificates):
        assert cert['pair'] == [i, j]
        rows, score, candidate_score = pair_model(edges, kept, faces, i, j)
        den, weights = cert['denominator'], cert['numerators']
        assert type(den) is int and den > 0 and len(weights) == len(rows)
        assert all(type(w) is int and w >= 0 for w in weights)
        residual = [den * c for c in score]
        rhs = 0
        for w, (row, cap) in zip(weights, rows):
            rhs += w * cap
            for t, coefficient in row:
                residual[t] -= w * coefficient
        # Add w times each valid row. For remaining coefficients use the bounds
        # 0 <= x_t <= 1, giving a rigorous upper bound on den times the score.
        upper_bound = rhs + sum(max(0, c) for c in residual)
        assert upper_bound == den * candidate_score, (i, j, upper_bound, den * candidate_score)
    print('Verified 21 rational bounds. The 286-edge, D=2 candidate is the unique lexicographic optimum for every pair.')


if __name__ == '__main__':
    verify()
