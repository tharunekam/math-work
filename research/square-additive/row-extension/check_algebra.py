"""Exact certificate for a five-column sum-of-squares extension curve, using table 27."""

from fractions import Fraction
from itertools import combinations, permutations
from math import isqrt, prod
import json


ROWS = (0, 172765224000, 737538048000, 6510186496000, 13154652979200)
COLUMNS = (160256102400, 1052577506304, 1672159334400, 3038624217225, 255810595046400)


def root(n):
    r = isqrt(n)
    return r if r * r == n else None


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, isqrt(p) + 1))]


def binary_rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            k = v.bit_length()
            if k not in basis:
                basis[k] = v
                break
            v ^= basis[k]
    return len(basis)


def signature(nonzero, primes):
    assert nonzero
    if isinstance(nonzero, Fraction):
        nonzero = nonzero.numerator * nonzero.denominator
    value = abs(nonzero)
    bits = int(nonzero < 0)
    for i, p in enumerate(primes, 1):
        while value % p == 0:
            value //= p
            bits ^= 1 << i
    return bits


def coordinate_signature(values, primes):
    return sum(signature(v, primes) << (j * (len(primes) + 1)) for j, v in enumerate(values))


def rank_witness(triple, primes):
    bs = [COLUMNS[j] for j in triple]
    a2 = sum(bs)
    a4 = sum(b * c for b, c in combinations(bs, 2))
    signatures = []
    for i in range(2):
        x = -bs[i]
        values = [x + b for b in bs]
        values[i] = prod(v for v in values if v)
        signatures.append(coordinate_signature(values[:2], primes))
    rows_used = []
    for i, x in enumerate(ROWS):
        roots = [root(x + b) for b in bs]
        if any(r is None for r in roots):
            continue
        y = prod(roots)
        rs = [-r for r in roots]
        pair_sum = sum(r * s for r, s in combinations(rs, 2))
        half_x = x + pair_sum
        half_y = -y - sum(rs) * pair_sum
        assert half_y and half_y**2 == prod(half_x + b for b in bs)
        slope = Fraction(3 * half_x**2 + 2 * a2 * half_x + a4, 2 * half_y)
        assert slope**2 - a2 - 2 * half_x == x
        assert slope * (half_x - x) - half_y == y
        signatures.append(coordinate_signature([half_x + b for b in bs[:2]], primes))
        rows_used.append(i + 1)
    rank = binary_rank(signatures)
    return {
        "columns": [j + 1 for j in triple],
        "rows_halved": rows_used,
        "descent_dimension_at_least": rank,
        "elliptic_rank_at_least": max(0, rank - 2),
    }


def cross_ratio(a, b, c, d):
    return Fraction((a - c) * (b - d), (a - d) * (b - c))


def stabilizer(points):
    a, b, c, *rest = points
    target = [cross_ratio(a, b, c, d) for d in rest]
    return [
        tuple(points.index(z) + 1 for z in perm)
        for perm in permutations(points)
        if [cross_ratio(*perm[:3], d) for d in perm[3:]] == target
    ]


def genus_two_witness(primes):
    signatures = []
    for i in range(4):
        values = [b - COLUMNS[i] for b in COLUMNS]
        values[i] = prod(v for v in values if v)
        signatures.append(coordinate_signature(values[:4], primes))
    good_rows = []
    for i, x in enumerate(ROWS, 1):
        roots = [root(x + b) for b in COLUMNS]
        if any(r is None for r in roots):
            continue
        rs = [-r for r in roots]
        syms = [sum(prod(group) for group in combinations(rs, j)) for j in range(6)]
        def u(t):
            return (x - t) ** 2 + syms[2] * (x - t) + syms[4]
        def w(t):
            return syms[1] * (x - t) ** 2 + syms[3] * (x - t) + syms[5]
        assert u(x) and w(x) == -prod(roots)
        # Both sides have degree at most five, so six exact evaluations prove the identity.
        for t in range(6):
            assert prod(t + b for b in COLUMNS) == w(t)**2 + (t - x) * u(t)**2
        for j, b in enumerate(COLUMNS):
            assert u(-b) == prod(rs[j] + other for k, other in enumerate(rs) if k != j)
            assert u(-b) != 0
        signatures.append(coordinate_signature([u(-b) for b in COLUMNS[:4]], primes))
        good_rows.append(i)
    dimension = binary_rank(signatures)
    return {
        "rows_halved": good_rows,
        "descent_dimension_at_least": dimension,
        "jacobian_rank_at_least": max(0, dimension - 4),
    }


def quartic_witness(indices, primes):
    bs = [COLUMNS[j] for j in indices]
    anchor, *other = bs
    gaps = [b - anchor for b in other]
    scale = prod(gaps)
    es = [scale // d for d in gaps]
    a2 = sum(es)
    a4 = sum(b * c for b, c in combinations(es, 2))
    signatures = []
    for i in range(2):
        values = [e - es[i] for e in es]
        values[i] = prod(v for v in values if v)
        signatures.append(coordinate_signature(values[:2], primes))
    good_rows = []
    for i, x in enumerate(ROWS, 1):
        roots = [root(x + b) for b in bs]
        if any(r is None for r in roots):
            continue
        px = Fraction(scale, x + anchor)
        py = Fraction(scale * prod(roots), (x + anchor)**2)
        assert py**2 == prod(px + e for e in es)
        # Subtract the point (0,scale); both have the same 2-descent class.
        slope = (py + scale) / px
        qx = slope**2 - a2 - px
        qy = slope * (px - qx) - py
        assert qy and qy**2 == prod(qx + e for e in es)
        rs = []
        for e in es:
            v = qx + e
            r = Fraction(isqrt(v.numerator), isqrt(v.denominator))
            assert r * r == v
            rs.append(r)
        if prod(rs) != -qy:
            rs[0] = -rs[0]
        assert prod(rs) == -qy
        pairs = sum(r * s for r, s in combinations(rs, 2))
        hx = qx + pairs
        hy = -qy - sum(rs) * pairs
        assert hy and hy**2 == prod(hx + e for e in es)
        tangent = (3 * hx**2 + 2 * a2 * hx + a4) / (2 * hy)
        assert tangent**2 - a2 - 2 * hx == qx
        assert tangent * (hx - qx) - hy == qy
        signatures.append(coordinate_signature([hx + e for e in es[:2]], primes))
        good_rows.append(i)
    dimension = binary_rank(signatures)
    return {
        "columns": [j + 1 for j in indices], "rows_used": good_rows,
        "descent_dimension_at_least": dimension, "elliptic_rank_at_least": max(0, dimension - 2),
    }


def main():
    primes = primes_upto(251)
    triples = [rank_witness(t, primes) for t in combinations(range(5), 3)]
    quartets = [quartic_witness(t, primes) for t in combinations(range(5), 4)]
    genus_two = genus_two_witness(primes)
    square_roots = [[root(x + b) for b in COLUMNS] for x in ROWS]
    failures = [(i + 1, j + 1) for i, row in enumerate(square_roots) for j, r in enumerate(row) if r is None]
    assert failures == [(5, 4)]
    exceptional = ROWS[4] + COLUMNS[3]
    k = isqrt(exceptional)
    assert k * k < exceptional < (k + 1) ** 2
    print(json.dumps({
        "catalog_id": 27,
        "rows": ROWS, "columns": COLUMNS, "square_roots": square_roots,
        "defect": {"row": 5, "column": 4, "sum": exceptional, "floor_sqrt": k},
        "quartic_cover_good_columns_one_based": [1, 2, 3, 5],
        "genera": {"four_absolute_roots": 5, "five_absolute_roots": 17, "five_relative_roots": 5},
        "branch_permutations_in_PGL2Q": stabilizer(COLUMNS),
        "primes_for_square_classes": primes,
        "triple_elliptic_quotients": triples,
        "quartet_elliptic_quotients": quartets,
        "genus_two_quotient": genus_two,
        "genus17_jacobian_rank_lower_bound_from_triples": sum(t["elliptic_rank_at_least"] for t in triples),
        "genus17_jacobian_rank_lower_bound": sum(t["elliptic_rank_at_least"] for t in triples + quartets) + genus_two["jacobian_rank_at_least"],
    }, indent=2))


if __name__ == "__main__":
    main()
