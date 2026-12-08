"""Check table 27 with Legendre-symbol minors, independently of valuation elimination."""

import hashlib
import json
import re
from fractions import Fraction
from itertools import combinations
from math import isqrt, prod
from pathlib import Path


def square_roots(values):
    result = []
    for value in values:
        value = Fraction(value)
        if value < 0:
            return None
        r = Fraction(isqrt(value.numerator), isqrt(value.denominator))
        if r*r != value:
            return None
        result.append(r)
    return result


def torsion_classes(labels):
    result = []
    for i in range(len(labels)-1):
        v = [b - labels[i] for b in labels]
        v[i] = prod(v[:i] + v[i+1:])
        result.append(v[:-1])
    return result


def half_classes(roots):
    return [
        prod(r+s for j, s in enumerate(roots) if j != i)
        for i, r in enumerate(roots[:-1])
    ]


def bareiss(matrix):
    a = [r[:] for r in matrix]
    sign, last = 1, 1
    for j in range(len(a)-1):
        pivot = next(i for i in range(j,len(a)) if a[i][j])
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            sign = -sign
        for i in range(j+1,len(a)):
            for k in range(j+1,len(a)):
                x = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                assert x % last == 0
                a[i][k] = x // last
        last = a[j][j]
    return sign * a[-1][-1]


def select_independent(vectors):
    indices, basis = [], {}
    for i, v in enumerate(vectors):
        z = sum(x << j for j, x in enumerate(v))
        while z:
            j = z.bit_length()-1
            if j not in basis:
                indices.append(i)
                basis[j] = z
                break
            z ^= basis[j]
    return indices


def character_minor(vectors):
    a = [[Fraction(x) for x in v] for v in vectors]
    columns, witnesses = [], []
    for p in range(3, 1000, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        for j in range(len(a[0])):
            residues = [v[j].numerator * v[j].denominator % p for v in a]
            if not all(residues):
                continue
            columns.append([int(pow(x, (p-1)//2, p) == p-1) for x in residues])
            witnesses.append([j+1, p])
    c = select_independent(columns)
    rectangle = [list(r) for r in zip(*(columns[j] for j in c))]
    r = select_independent(rectangle)
    submatrix = [rectangle[i] for i in r]
    determinant = bareiss(submatrix)
    assert determinant % 2
    return {
        "row_indices_zero_based": r,
        "coordinate_one_based_and_prime": [witnesses[j] for j in c],
        "binary_matrix_rows": ["".join(map(str, row)) for row in submatrix],
        "integer_determinant": determinant,
        "dimension": len(c),
    }


def quotient_certificate(indices, A, B):
    labels = [B[i] for i in indices]
    if len(labels) == 4:
        b, *other = labels
        d = prod(c-b for c in other)
        e = [d//(c-b) for c in other]
    else:
        e = labels
    vectors = torsion_classes(e)
    rows = []
    for index, a in enumerate(A, 1):
        r = square_roots([a+b for b in labels])
        if r is None:
            continue
        if len(labels) == 4:
            x = Fraction(d, a+b)
            y = Fraction(d * prod(r), (a+b)**2)
            slope = (y+d)/x
            t = slope**2 - sum(e) - x
            w = slope*(x-t) - y
            r = square_roots([t+v for v in e])
            assert r is not None
            if prod(r) != -w:
                r[-1] = -r[-1]
            assert prod(r) == -w
        # In odd degree all signs can be reversed together. This selects one of ±P.
        vec = half_classes(r)
        assert all(vec)
        vectors.append(vec)
        rows.append(index)
    minor = character_minor(vectors)
    return {
        "column_indices_one_based": [i+1 for i in indices],
        "input_rows_after_torsion_rows": rows,
        "minor": minor,
        "rank_lower_bound": minor["dimension"] - (len(e)-1),
    }


def main():
    base = Path(__file__).parent
    primary = json.loads((base/"row_extension_certificate.json").read_text())
    raw = (base/"catalog27-source.txt").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == "2d00e6910c44600f8928dc983381d86d24cf085d4223f45232799c7234a14a57"
    record = re.search(rb"^  27 ([0-9,]+) \| ([0-9,]+) \| 5,4\r?$", raw, re.MULTILINE)
    assert record is not None
    A, B = ([int(z) for z in group.split(b",")] for group in record.groups())
    assert A == primary["rows"] and B == primary["columns"]
    parts = [
        quotient_certificate(I, A, B)
        for size in (3,4,5) for I in combinations(range(5), size)
    ]
    ranks = [p["rank_lower_bound"] for p in parts]
    expected = [p["elliptic_rank_at_least"] for p in primary["triple_elliptic_quotients"]]
    expected += [p["elliptic_rank_at_least"] for p in primary["quartet_elliptic_quotients"]]
    expected += [primary["genus_two_quotient"]["jacobian_rank_at_least"]]
    assert all(a >= b for a,b in zip(ranks, expected, strict=True))
    print(json.dumps({"components": parts, "summed_rank_lower_bound": sum(ranks)}, indent=2))


if __name__ == "__main__":
    main()
