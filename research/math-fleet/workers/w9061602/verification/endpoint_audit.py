"""Finite checks for the endpoint code used by the Erdős 1191(i) reduction."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import isqrt
import json


def is_sidon(points):
    sums = [x + y for x, y in combinations_with_replacement(sorted(points), 2)]
    return len(sums) == len(set(sums))


def lower_endpoints(points):
    pairs = list(combinations(sorted(points), 2))
    return {y - x: x for x, y in pairs}


def consistent(code):
    endpoints = {p for d, x in code.items() for p in (x, x + d)}
    return all(code.get(z - y, 0) == y for y, z in combinations(sorted(endpoints), 2))


def endpoint_sum(code, horizon):
    return sum(isqrt(horizon // x) for d, x in code.items() if 1 <= d <= horizon and x > 0)


def counted_squares(code, horizon):
    return sum(1 for d, x in code.items() for j in range(1, isqrt(horizon) + 1)
               if d <= horizon and x * j * j <= horizon)


def check_subsets(width):
    counts = Counter()
    for mask in range(1 << width):
        points = {i + 1 for i in range(width) if mask & (1 << i)}
        counts['subsets'] += 1
        if not is_sidon(points):
            continue
        counts['sidon_sets'] += 1
        shifted = {p + 1 for p in points}
        code = lower_endpoints(shifted)
        assert consistent(code)
        for d in range(1, width + 1):
            for x in range(width + 1):
                assert (code.get(d, 0) == x + 1) == (x in points and x + d in points)
        for horizon in range(2 * width + 1):
            assert endpoint_sum(code, horizon) == counted_squares(code, horizon)
        if len(points) >= 2:
            assert {p for d, x in code.items() for p in (x, x + d)} == shifted
    return dict(counts)


def check_codes(width):
    counts = Counter()
    for entries in product(*(range(width - d + 1) for d in range(1, width))):
        code = {d: x for d, x in enumerate(entries, start=1) if x}
        counts['codes'] += 1
        if consistent(code):
            counts['consistent_codes'] += 1
            points = {p for d, x in code.items() for p in (x, x + d)}
            assert is_sidon(points)
            assert lower_endpoints(points) == code
    return dict(counts)


if __name__ == '__main__':
    print(json.dumps({'positive_sets_in_1_to_12': check_subsets(12),
                      'all_codes_with_endpoints_in_1_to_9': check_codes(9)}, indent=2))
