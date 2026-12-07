"""Count actual line incidences for two translated parabolas over odd prime fields."""

import json
from math import isqrt


def odd_primes_upto(limit):
    return [
        p
        for p in range(3, limit + 1, 2)
        if all(p % d for d in range(3, isqrt(p) + 1, 2))
    ]


def census(p):
    points = [(x, (x * x + delta) % p) for x in range(p) for delta in (0, 1)]
    assert len(set(points)) == 2 * p
    counts = [0] * 5
    counts[2] = p  # Each vertical line passes through its own two points.
    for slope in range(p):
        intercept_counts = [0] * p
        for x, y in points:
            intercept_counts[(y - slope * x) % p] += 1
        for multiplicity in intercept_counts:
            assert multiplicity <= 4
            counts[multiplicity] += 1
    sign = 1 if p % 4 == 1 else -1
    assert counts[2:] == [p * (p + 1) // 2, p * (3 + sign) // 2,
                          p * (p - 4 - sign) // 4]
    assert sum(counts) == p * (p + 1)
    assert counts[2] >= 3 + counts[4]
    assert counts[2] + 3 * counts[3] + 6 * counts[4] == p * (2 * p - 1)
    return {"p": p, "points": 2 * p, "counts_by_multiplicity_0_to_4": counts}


if __name__ == "__main__":
    rows = [census(p) for p in odd_primes_upto(251)]
    print(json.dumps({
        "scope": "Direct affine line census over each odd prime field through 251.",
        "primes": len(rows),
        "affine_lines_checked": sum(row["p"] * (row["p"] + 1) for row in rows),
        "cases": rows,
    }, indent=2))
