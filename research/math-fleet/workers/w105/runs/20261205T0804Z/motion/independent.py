"""Verify the fixed Sun displacement example by scanning every first free root."""
from bisect import bisect_left, bisect_right
from itertools import product
import json


def restricted_squares(prime, limit):
    """Enumerate the square of every nonnegative power product 2**a * prime**b."""
    terms = set()
    root_power = 1
    while root_power * root_power <= limit:
        root = root_power
        while root * root <= limit:
            terms.add(root * root)
            root *= 2
        root_power *= prime
    return terms


def is_square_in_interval(value, lower, upper):
    """Test membership by binary search among the permitted second roots."""
    while lower <= upper:
        middle = (lower + upper) // 2
        square = middle * middle
        if square == value:
            return True
        if square < value:
            lower = middle + 1
        else:
            upper = middle - 1
    return False


def verify():
    r = 1_000_002
    radius = r
    witness = [1, 1, 3*r*r + 4*r + 1, 4*r*r - 3*r]
    n = sum(z*z for z in witness)
    x_center, y_center = 5*r*r + 3, r + 3
    assert x_center**2 <= n-2 < (x_center+1)**2
    assert y_center**2 <= n-2-x_center**2 < (y_center+1)**2

    x_min, x_max = max(0, x_center-radius), x_center+radius
    y_min, y_max = max(0, y_center-radius), y_center+radius
    smooth3, smooth5 = (restricted_squares(p, n) for p in (3, 5))
    offsets = sorted({u+v for u, v in product(smooth3, smooth5) if u+v <= n})
    candidates = 0
    found = []
    for x in range(x_min, x_max+1):
        remainder = n-x*x
        first = bisect_left(offsets, remainder-y_max*y_max)
        after = bisect_right(offsets, remainder-y_min*y_min)
        for index in range(first, after):
            offset = offsets[index]
            candidates += 1
            if is_square_in_interval(remainder-offset, y_min, y_max):
                found.append([x, offset])
    return {
        "R": r,
        "N": n,
        "radius": radius,
        "known_roots": witness,
        "centers": [x_center, y_center],
        "first_root_range_inclusive": [x_min, x_max],
        "second_root_range_inclusive": [y_min, y_max],
        "restricted_square_counts": [len(smooth3), len(smooth5)],
        "distinct_positive_offsets_at_most_n": len(offsets),
        "first_roots_scanned": x_max-x_min+1,
        "square_tests": candidates,
        "matches": found,
    }


if __name__ == "__main__":
    result = verify()
    print(json.dumps(result, indent=2))
    if result["matches"]:
        raise SystemExit("the given box contains an exact representation")
