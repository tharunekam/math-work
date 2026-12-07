"""Check exact ordinary triple sums and all signed labels in prescribed positive intervals."""
from itertools import combinations_with_replacement
import json
import random


def b3(row):
    totals = {a + b + c for a, b, c in combinations_with_replacement(row, 3)}
    n = len(row)
    return len(totals) == n * (n + 1) * (n + 2) // 6


def make_row(q, width):
    rng = random.Random(20261207 + 1000 * width + q)
    limit = 12 * (3 * width) ** 5
    row = []
    blocks = []
    for index in range(1, width + 1):
        label = q + index
        # Small examples can use a much tighter search interval than the general
        # existence bound. Every accepted row is checked separately.
        initial = min(limit, max(30, 4 * (3 * width) ** 3,
                                 (3 * width) ** 5 // 4 if width > 4 else 0))
        for trial in range(10000):
            cap = min(limit, initial * (1 + trial // 100))
            u, v = sorted(rng.sample(range(1, cap + 1), 2))
            w = u + v + label
            candidate = sorted(row + [u, v, w])
            if len(set(candidate)) != len(candidate) or not b3(candidate):
                continue
            future = set(range(label + 1, q + width + 1))
            if any(h - x - y in future for h in candidate for x, y in
                   combinations_with_replacement(candidate, 2)):
                continue
            row, blocks = candidate, blocks + [[u, v, w]]
            break
        else:
            raise RuntimeError((q, width, label))

    gaps = {b - a for a in row for b in row if b > a}
    by_label = {t: [a for a in row if t + a in gaps]
                for t in range(q + 1, q + width + 1)}
    for i, (u, v, w) in enumerate(blocks, q + 1):
        assert w - u - v == i
        assert by_label[i] == [u, v]
    assert b3(row) and sum(map(len, by_label.values())) == 2 * width
    assert max(row) <= q + width + 2 * limit
    return {"offset": q, "width": width, "sites": row, "blocks": blocks,
            "tripleSums": len(row) * (len(row) + 1) * (len(row) + 2) // 6,
            "actualPositiveGaps": len(gaps), "windowIncidences": 2 * width,
            "ordinaryB3": True, "upperBound": q + width + 2 * limit}


if __name__ == "__main__":
    examples = [(0, 1), (17, 4), (1, 8), (1009, 12), (10 ** 9 + 7, 20)]
    print(json.dumps({"examples": [make_row(q, width) for q, width in examples]},
                     indent=2))
