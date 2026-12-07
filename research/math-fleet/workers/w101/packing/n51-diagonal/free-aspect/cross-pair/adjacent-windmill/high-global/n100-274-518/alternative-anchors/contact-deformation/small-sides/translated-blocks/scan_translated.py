"""Enumerate possible square areas of translated consecutive oblongs."""
from itertools import combinations, product
from math import isqrt
import json


def area(shift, length):
    s1 = length * (length + 1) // 2
    s2 = length * (length + 1) * (2 * length + 1) // 6
    return length * shift * (shift + 1) + (2 * shift + 1) * s1 + s2


def width_window(shift, length, side):
    """Shortest and longest possible exact line cardinalities, using distinct labels."""
    low = next((r for r in range(1, length + 1)
                if r * (shift + length + 1) - r * (r - 1) // 2 >= side), length + 1)
    high = next((r - 1 for r in range(1, length + 1)
                 if r * (shift + 1) + r * (r - 1) // 2 > side), length)
    return low, high


def candidate_blocks(max_length):
    rows = []
    attempted = square_areas = 0
    for n in range(3, max_length + 1):
        for t in range(2 * n * n):
            attempted += 1
            a = area(t, n)
            s = isqrt(a)
            if s * s != a:
                continue
            square_areas += 1
            low, high = width_window(t, n, s)
            total = n * (2 * t + n + 2)
            if 2 * s * low <= total <= 2 * s * high:
                rows.append([n, t, s, low, high])
    return {"maxLength": max_length, "shiftsTested": attempted,
            "squareAreas": square_areas, "passingLineMean": rows}


def divisors(n):
    out = [1]
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                e += 1
                n //= p
            out = [v * p ** i for v in out for i in range(e + 1)]
        p = 3 if p == 2 else p + 2
    return out if n == 1 else out + [v * n for v in out]


def factor_pairs(max_root):
    rows = []
    for m in range(2, max_root + 1):
        n = m * m
        constant = n * (n * n - 4) // 3
        for d in divisors(constant):
            e = constant // d
            if d > e or (d + e) % 4 or (e - d) % (2 * m):
                continue
            twice_shift = (e - d) // (2 * m) - n - 2
            if twice_shift < 0 or twice_shift % 2:
                continue
            t, s = twice_shift // 2, (d + e) // 4
            assert s * s == area(t, n)
            rows.append([n, t, s, d, e])
    return sorted(rows)


def four_tile_lines():
    rows = []
    for ks in combinations(range(36, 59), 4):
        for rotations in product((0, 1), repeat=4):
            widths = tuple(k + a for k, a in zip(ks, rotations))
            if sum(widths) == 230:
                rows.append([ks, widths])
    assert len(rows) == 1
    return {"inventory": [36, 58], "side": 230, "fourTileLines": rows,
            "requiredDeficitFromFive": 2 * 230 * 5 - sum(2 * k + 1 for k in range(36, 59)),
            "maximumLinesUsingTile55AtWidth56": 55}


if __name__ == "__main__":
    result = candidate_blocks(200)
    result["factorPairsThroughM100"] = factor_pairs(100)
    result["minimalFourTileLineObstruction"] = four_tile_lines()
    print(json.dumps(result, separators=(",", ":")))
