"""Enumerate the possible square areas complementary to a side-140 tiling."""
import argparse
import json
from math import isqrt


def compatible_prefixes(limit):
    residues = {r * r % 64 for r in range(64)}
    matches = []
    for n in range(48, limit + 1):
        total = n * (n + 1) * (n + 2) // 3
        remaining = total - 140**2
        if remaining % 64 not in residues:
            continue
        side = isqrt(remaining)
        if side * side == remaining:
            x = 3 * (n + 1)
            y = 9 * side
            assert y**2 == x**3 - 9*x - 1587600
            matches.append({"prefix": n, "side": side, "curve_point": [x, y]})
    return matches


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=8_000_000)
    args = parser.parse_args()
    if args.limit < 48:
        parser.error("the first candidate prefix is 48")
    print(json.dumps({"inclusive_range": [48, args.limit],
                      "matches": compatible_prefixes(args.limit)}, indent=2))
