"""Verify an explicit two-class coloring witness for each of 837 target-total pairs."""
import json
from collections import Counter
from math import comb, isqrt
from pathlib import Path


def require(condition, why):
    if not condition:
        raise ValueError(why)


def check(row):
    require(len(row) == 7 and all(type(n) is int for n in row), "integer witness")
    m, c, h, a, b, r, q = row
    level = m - h - r
    require(14303 <= m <= 64879 and c > m, "target and total")
    require(1 <= h <= 4 and 2 <= min(a, b) and r >= 1, "roles and palette")
    require(c == h + a * b + r and max(a, b) < level, "total and class sizes")
    require(all(level % x or level // x > b for x in range(1, a + 1)),
            "forbidden factorization")
    t = (level + a - 1) // a
    require(2 <= t <= b, "saturation threshold")
    if q == 0:
        require(r == 1, "single internal color")
        return "single"
    if q > 0:
        require(2 <= q < t and q < b <= q * q and r <= q + 1, "finite plane")
        require(all(q % d for d in range(2, isqrt(q) + 1)), "prime order")
        return "field"
    require(q == -1 and r >= 2, "random-color mode")
    edges = t * (t - 1) // 2
    require(comb(b, t) * r * (r - 1) ** edges < r ** edges, "union bound")
    return "random"


def main():
    rows = json.loads(Path(__file__).with_name("affine-witnesses.json").read_text())
    pairs = [row[:2] for row in rows]
    require(pairs == sorted(pairs) and len({tuple(p) for p in pairs}) == 837 == len(pairs),
            "sorted unique target-total pairs")
    counts = Counter(check(row) for row in rows)
    require(counts == {"single": 14, "field": 730, "random": 93}, "mode counts")
    print(dict(counts), len({p[0] for p in pairs}), "distinct targets")


if __name__ == "__main__":
    main()
