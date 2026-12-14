# q-leaf extension of the independent exact symmetric-matrix review.
"""Independent exact matrix review of the E128 alternate-heavy certificate.

Uses Fraction and symmetric matrices, instead of the original verifier's
upper-triangle coefficient vectors.  This checks the finite rational argument,
not a Lean theorem or the registered 16-vertex target.

Graph and certificate framework: W9061604, source commit
cab699ae1168696a0bef6ff3be234429737df6b2. Review: session82f0.
"""

import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

LABELS = tuple(range(1, 13)) + (14,)
N = len(LABELS)
HEAVY = frozenset((1, 2, 3, 4, 5, 6, 7, 9))
ONE = (Q(1),) * N
ZERO = (Q(0),) * N
EYE = tuple(tuple(Q(i == j) for j in range(N)) for i in range(N))


def graph_edges():
    # Literal registered Vega16 adjacency, restricted to the claimed donor.
    edges = set()
    for x in range(8):
        for y in range(x + 1, 8):
            if 3 <= (y - x) % 8 <= 5:
                edges.add((x, y))
        group = (8, 11) if x < 3 else (9, 12) if x < 6 else (10, 13)
        edges.update((x, y) for y in group)
    for x in range(6):
        edges.add(tuple(sorted((8+x, 8+(x+1) % 6))))
    edges.update((x, 14) for x in (8, 10, 12))
    edges.update((x, 15) for x in (9, 11, 13, 14))
    return tuple(sorted((LABELS.index(i), LABELS.index(j))
                        for i, j in edges if i in LABELS and j in LABELS))


EDGES = graph_edges()


def bits(mask):
    return tuple((mask >> i) & 1 for i in range(N))


def independent(mask):
    return all(not ((mask >> i) & (mask >> j) & 1) for i, j in EDGES)


MAXIMAL = tuple(mask for mask in range(1 << N) if independent(mask)
                and all(mask >> i & 1 or not independent(mask | 1 << i)
                        for i in range(N)))


def matrix_product(a, b):
    # w^T M w = (a.w)(b.w), with M symmetric.
    return [[(a[i]*b[j] + b[i]*a[j])/2 for j in range(N)] for i in range(N)]


def subtract_scaled(a, scale, b):
    for i in range(N):
        for j in range(N):
            a[i][j] -= scale*b[i][j]


def lower_bound(rows, target, dual):
    coeff = [Q(0)] * N
    value = Q(0)
    used = set()
    for k, text in dual:
        assert type(k) is int and 0 <= k <= len(rows) and k not in used
        used.add(k)
        q = Q(text)
        if k == 0:
            row, rhs = ONE, Q(1)
        else:
            assert q >= 0
            row, rhs = rows[k-1]
        value += q*rhs
        coeff = [x + q*r for x, r in zip(coeff, row)]
    assert all(x <= t for x, t in zip(coeff, target))
    return value


def check(packet):
    alpha = Q(packet["alpha"])
    assert packet["orientation"] == []
    rows = [(tuple(-x for x in bits(mask)), -alpha) for mask in MAXIMAL]
    rows.append((tuple(int(v in HEAVY) for v in LABELS), Q(1, 2)))
    leaves = []
    splits = []

    def visit(node, depth):
        assert isinstance(node, list)
        if node[0] == "b":
            assert len(node) == 5
            _, normal, rhs, left, right = node
            assert len(normal) == N and all(type(x) is int for x in normal)
            rhs = Q(rhs)
            splits.append({"depth": depth, "normal": normal, "threshold": str(rhs)})
            rows.append((tuple(normal), rhs))
            visit(left, depth+1)
            rows[-1] = (tuple(-x for x in normal), -rhs)
            visit(right, depth+1)
            rows.pop()
            return
        assert node[0] in ("r", "q") and len(node) == 2
        if node[0] == "r":
            products, halves = node[1]
            squares = []
        else:
            products, halves, squares = node[1]
            assert isinstance(squares, list)
        normals = EYE + tuple(tuple(Q(x)-rhs for x in row) for row, rhs in rows)
        residual = [[Q(1, 25) for _ in range(N)] for _ in range(N)]
        for i, j, text in products:
            assert type(i) is int and type(j) is int and 0 <= i <= j < len(normals)
            q = Q(text)
            assert q >= 0
            subtract_scaled(residual, q, matrix_product(normals[i], normals[j]))
        for normal, text in squares:
            assert isinstance(normal, list) and len(normal) == N
            assert all(type(x) is int for x in normal)
            q = Q(text)
            assert q >= 0
            rational_normal = tuple(map(Q, normal))
            subtract_scaled(residual, q, matrix_product(rational_normal, rational_normal))
        weight = Q(0)
        capacity_slacks = []
        for mask, pivot, text, lo, hi in halves:
            assert type(mask) is int and 0 <= mask < (1 << N)
            assert type(pivot) is int and 0 <= pivot < N and not (mask >> pivot & 1)
            q = Q(text)
            assert q > 0
            selected = bits(mask)
            lower = lower_bound(rows, tuple(-x for x in selected), lo)
            upper = lower_bound(rows, tuple(x + EYE[pivot][i] for i, x in enumerate(selected)), hi)
            assert lower >= -Q(1, 2) and upper >= Q(1, 2)
            capacity_slacks.extend((lower + Q(1, 2), upper - Q(1, 2)))
            forms = [EYE[i] if selected[i] else ZERO for i in range(N)]
            forms[pivot] = tuple(Q(1, 2)-x for x in selected)
            # Two directed copies of each undirected edge.
            for i, j in EDGES:
                subtract_scaled(residual, 2*q, matrix_product(forms[i], forms[j]))
            weight += q
        assert weight == 1
        assert all(x >= 0 for row in residual for x in row)
        assert all(residual[i][j] == residual[j][i] for i in range(N) for j in range(N))
        leaves.append({"depth": depth, "products": len(products), "halves": len(halves),
                       "squares": len(squares), "leaf_tag": node[0],
                       "min_matrix_residual": str(min(x for row in residual for x in row)),
                       "min_capacity_slack": str(min(capacity_slacks))})

    visit(packet["tree"], 0)
    return {
        "status": "independent_exact_rational_matrix_check_passed",
        "lean_kernel_verdict": False,
        "registered_root_proved": False,
        "alpha": str(alpha), "labels": LABELS, "heavy": sorted(HEAVY),
        "undirected_edges": len(EDGES), "maximal_independent_sets": len(MAXIMAL),
        "order_assumptions": [], "leaves": len(leaves), "splits": len(splits),
        "max_depth": max(x["depth"] for x in leaves),
        "product_multipliers": sum(x["products"] for x in leaves),
        "square_multipliers": sum(x["squares"] for x in leaves),
        "r_leaves": sum(x["leaf_tag"] == "r" for x in leaves),
        "q_leaves": sum(x["leaf_tag"] == "q" for x in leaves),
        "half_instances": sum(x["halves"] for x in leaves),
        "capacity_duals": 2*sum(x["halves"] for x in leaves),
        "symmetric_matrix_entries_checked": N*N*len(leaves),
        "all_splits_subset_mass_at_half": all(
            set(x["normal"]) <= {0, 1} and x["threshold"] == "1/2" for x in splits),
        "leaf_details": leaves,
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("packet", type=Path)
    args = cli.parse_args()
    raw = args.packet.read_bytes()
    report = check(json.loads(raw))
    report.update(certificate_bytes=len(raw), certificate_sha256=hashlib.sha256(raw).hexdigest(),
                  reviewer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
