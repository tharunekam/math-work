"""Check the two-radii square-root cover construction using exact rationals."""
from collections import Counter
from fractions import Fraction
import json
import sys


def verify(k):
    if k < 50:
        raise ValueError("The construction is proved for k >= 50.")
    d = 100 * k * k
    d2 = d * d
    D2 = d2 + 45
    centers = range(1, k + 1)
    points = set()
    for i in centers:
        for j in centers:
            if i == j:
                continue
            x = Fraction(i + j, 2) - Fraction(45, 2 * (j - i))
            y2 = d2 - (x - i) ** 2
            assert 1 - k <= x <= 2 * k and (d - 1) ** 2 <= y2 <= d2
            assert (x - j) ** 2 + y2 == D2
            points.add((x, y2))

    assert (3 * k) ** 2 + 1 < d2
    assert 4 * len(points) >= k * (k - 1)
    special = {(Fraction(t), Fraction(d2 - m * m))
               for t in range(10, k - 8) for m in (2, 6)}
    assert len(special) == 2 * (k - 18) and special <= points
    histogram = Counter()
    for x, y2 in points:
        squares = [(x - i) ** 2 + y2 for i in centers]
        small = squares.count(d2)
        large = squares.count(D2)
        assert small in (1, 2) and large in (1, 2)
        if (x, y2) in special:
            assert (small, large) == (2, 2)
        histogram[small, large] += 1
    n = k + len(points)
    md = sum(u * count for (u, v), count in histogram.items())
    mD = sum(v * count for (u, v), count in histogram.items())
    assert md > n and mD > n
    return {"k": k, "d": d, "D_squared": D2, "X_size": len(points),
            "A_size": n, "special_size": len(special),
            "multiplicity_d": md, "multiplicity_D": mD,
            "contact_degree_histogram": {f"{u},{v}": count
                                         for (u, v), count in sorted(histogram.items())}}


if __name__ == "__main__":
    print(json.dumps(verify(int(sys.argv[1]) if len(sys.argv) > 1 else 50), indent=2))
