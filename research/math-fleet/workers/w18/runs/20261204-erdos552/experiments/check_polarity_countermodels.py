"""Exact finite checks of the paper polarity countermodels; no Lean claims."""

from collections import Counter
from fractions import Fraction
import json
from pathlib import Path


def normalize(p, q):
    a = next(x for x in p if x % q)
    inv = pow(a, -1, q)
    return tuple(x * inv % q for x in p)


def check(q, k):
    points = [(1, y, z) for y in range(q) for z in range(q)]
    points += [(0, 1, z) for z in range(q)] + [(0, 0, 1)]
    absolute = {p for p in points if (p[0] * p[2] - p[1] ** 2) % q == 0}
    assert len(absolute) == q + 1
    if k == 1:
        extra = set()
    elif k == 2:
        extra = {normalize(p, q) for p in [(2, 1, 0), (0, 1, 0), (0, 1, 2)]}
    else:
        assert q >= k * k - 1
        extra = {(1, a, (a * a + 1) % q) for a in range(k * k - 1)}
    assert len(extra) == k * k - 1
    assert not (extra & absolute)
    vertices = [p for p in points if p not in absolute | extra]
    N = len(vertices)
    d = q - k
    assert N == d * d + 2 * k * d + 1 == q * q - k * k + 1
    adjacency = [0] * N
    for i, (x, y, z) in enumerate(vertices):
        for j in range(i):
            X, Y, Z = vertices[j]
            if (x * Z + z * X - 2 * y * Y) % q == 0:
                adjacency[i] |= 1 << j
                adjacency[j] |= 1 << i
    degrees = [a.bit_count() for a in adjacency]
    assert min(degrees) >= d
    defect_degrees = [0] * N
    for i in range(N):
        for j in range(i):
            codegree = (adjacency[i] & adjacency[j]).bit_count()
            assert codegree <= 1
            if codegree == 0:
                defect_degrees[i] += 1
                defect_degrees[j] += 1
    excess = [degree - d for degree in degrees]
    mean = Fraction(sum(excess), N)
    variance = Fraction(sum(e * e for e in excess), N) - mean * mean
    S = Fraction(sum(defect_degrees), N)
    if k == 1:
        assert Counter(degrees) == Counter({q - 1: q * (q + 1) // 2, q + 1: q * (q - 1) // 2})
        assert Counter(defect_degrees) == Counter({2 * (q - 1): q * (q + 1) // 2, 0: q * (q - 1) // 2})
        assert mean == Fraction(q - 1, q)
        assert variance == 1 - Fraction(1, q * q)
        assert S == q - Fraction(1, q)
    return {
        "q": q, "k": k, "N": N, "d": d,
        "degree_counts": dict(sorted(Counter(degrees).items())),
        "min_degree": min(degrees), "max_degree": max(degrees),
        "mean_excess": str(mean), "variance_excess": str(variance),
        "mean_defect_degree": str(S),
        "max_pair_codegree": 1,
    }


if __name__ == "__main__":
    cases = [(3, 1), (3, 2), (5, 1), (5, 2), (11, 1), (11, 2),
             (11, 3), (17, 4), (29, 5), (31, 1), (31, 2), (31, 3)]
    result = {
        "status": "exact finite enumeration only; paper construction is not Lean-formalized",
        "cases": [check(q, k) for q, k in cases],
    }
    target = Path(__file__).with_name("polarity-countermodel-checks.json")
    target.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"cases_checked": len(cases), "all_assertions_passed": True, "output": str(target)}))
