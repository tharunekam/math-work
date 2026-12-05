"""Exhaust the normalized exponential-line parameters for the H15 field."""
from collections import Counter
from math import isqrt


def check(p=33287, coefficient=5):
    assert p > 2 and all(p % v for v in range(2, isqrt(p) + 1))
    bounds = [coefficient * (k + 1) * 4**k for k in range(3)]
    assert bounds[-1] < p
    inverse = [0] + [pow(n, -1, p) for n in range(1, bounds[-1] + 1)]
    passed = [0] * len(bounds)
    best = (0, None)
    for generator in range(1, p):
        value = 1
        slope = [0]
        for n in range(1, bounds[-1] + 1):
            value = value * generator % p
            slope.append((value - 1) * inverse[n] % p)
        first = set(slope[1:bounds[0] + 1]) - {0}
        passed[0] += len(first)
        counts = Counter(slope[1:bounds[1] + 1])
        second = [c for c in first if counts[c] >= 2]
        passed[1] += len(second)
        counts.update(slope[bounds[1] + 1:])
        passed[2] += sum(counts[c] >= 4 for c in second)
        for c in second:
            size = 1 + counts[c]
            if size > best[0]:
                best = (size, (generator, c, [0] + [n for n in range(1, bounds[-1] + 1) if slope[n] == c]))
    print(f"p={p}, coefficient={coefficient}, bounds={bounds}")
    print(f"Number of normalized lines passing successive rank tests: {passed}")
    print(f"Maximum occupancy through {bounds[2]} conditional on the first two tests: {best}")
    return passed


if __name__ == "__main__":
    check()
