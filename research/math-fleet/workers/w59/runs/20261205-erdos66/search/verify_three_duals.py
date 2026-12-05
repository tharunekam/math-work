"""Verify the three remaining H4382 four-deletion cases with exact row inequalities."""
import argparse
import json
from collections import Counter
from math import isqrt
from pathlib import Path


def check_case(donor, H, low, high, item, expected_deletions=4):
    removed = set(item["deleted"])
    assert len(removed) == expected_deletions and removed <= donor
    base = donor - removed
    rows = Counter(x + y for x in base for y in base if x + y <= H)
    assert all(rows[n] <= high[n] for n in high)
    free = []
    for x in range(H):
        if x in donor or 64 <= 2 * x <= H and rows[2 * x] + 1 > high[2 * x]:
            continue
        if all(rows[x+y] + 2 <= high[x+y] for y in base if 64 <= x+y <= H):
            free.append(x)
    assert free and 2 * min(free) > H
    if "eligible" in item:
        assert len(free) == item["eligible"]
        for n in high:
            if rows[n] < low[n]:
                assert rows[n] + 2 * sum(n-x in base for x in free) >= low[n]
    # All new coordinates are above H/2, so every row is now linear.
    coefficients = dict.fromkeys(free, 0)
    rhs = 0
    for kind, index, weight in item["certificate"]:
        assert type(weight) is int and weight > 0
        if kind in ("min", "max"):
            assert index in coefficients
            if kind == "max":
                coefficients[index] += weight
                rhs += weight
            else:
                coefficients[index] -= weight
        else:
            assert kind in ("ceiling", "floor") and 64 <= index <= H
            sign = 1 if kind == "ceiling" else -1
            bound = high[index] if kind == "ceiling" else low[index]
            # After applying sign, twice an integer is at most this slack.
            rhs += weight * ((sign * (bound - rows[index])) // 2)
            for x in free:
                if index - x in base:
                    coefficients[x] += sign * weight
    assert all(value == 0 for value in coefficients.values()) and rhs < 0
    if "rhs" in item:
        assert rhs == item["rhs"]
    print(f"deleted {sorted(removed)}, {len(free)} variables, contradiction 0 <= {rhs}")
    return tuple(sorted(removed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    root = Path(__file__).resolve().parent
    parser.add_argument("donor", type=Path, nargs="?", default=root / "4382.in")
    parser.add_argument("certificates", type=Path, nargs="?", default=root / "three-supersets-dual.json")
    args = parser.parse_args()
    import sys
    if sys.flags.optimize:
        raise RuntimeError("run without -O to enable all certificate checks")
    H, size, *points = map(int, args.donor.read_text().split())
    donor = set(points)
    assert H == 4382 and len(donor) == size == len(points) and all(0 <= x < H for x in donor)
    low, high = {}, {}
    for n in range(64, H + 1):
        k = (n + 1).bit_length() - 1
        radius = 1 + isqrt(k - 1)
        low[n], high[n] = 2 * (k - radius), 2 * (k + radius)
    cases = {check_case(donor, H, low, high, item) for item in json.loads(args.certificates.read_text())}
    assert cases == {(4187, 4207, 4346, 4377), (4187, 4207, 4346, 4376), (4187, 4207, 4299, 4346)}
    print("three integer dual certificates verified, exit 0")


if __name__ == "__main__":
    main()
