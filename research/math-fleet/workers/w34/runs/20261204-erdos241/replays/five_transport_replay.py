"""Exact replay of the five-label transport identity in integer and torsion models."""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import json


def is_b3(a, mod):
    triple_sums = [mod(sum(p)) for p in combinations_with_replacement(a, 3)]
    return len(triple_sums) == len(set(triple_sums))


def verify(a, mod, universe, stats):
    m = len(a)
    g = Counter(mod(b + c - d) for b, c, d in product(a, repeat=3))
    pure = Counter(mod(b + c + d) for b, c, d in product(a, repeat=3))
    j = {mod(u + u - v) for u, v in product(a, repeat=2)}
    assert len(j) == m * m
    pairs = list(product(a, repeat=2))
    support = set(g)
    left = Counter(mod(z - u + v) for z in support for u, v in pairs)
    right = Counter(mod(u + v - z) for z in support for u, v in pairs)
    jleft = Counter(mod(z - u + v) for z in j for u, v in pairs)
    jright = Counter(mod(u + v - z) for z in j for u, v in pairs)
    xs = universe if universe is not None else sorted(set(left) | set(right) | {0})
    for x in xs:
        delta = left[x] - right[x]
        assert 2 * delta == jleft[x] - jright[x]
        assert jleft[x] == sum(g[mod(u + u - x)] for u in a)
        assert jright[x] == sum(pure[mod(x + u + u)] for u in a)
        assert 0 <= jleft[x] <= 4 * m
        assert 0 <= jright[x] <= 6 * m
        assert -3 * m <= delta <= 2 * m
        stats["shifts"] += 1
        if m:
            for key, d in (("largest_positive_ratio", delta), ("largest_negative_ratio", -delta)):
                old = stats[key]
                if d * old[1] > old[0] * m:
                    stats[key] = [d, m]
    stats["sets"] += 1


def main():
    stats = {"sets": 0, "shifts": 0, "largest_positive_ratio": [0, 1],
             "largest_negative_ratio": [0, 1]}
    ident = lambda x: x
    for m in range(5):
        for a in combinations(range(13), m):
            if is_b3(a, ident):
                verify(a, ident, None, stats)
    for m in (5, 6):
        a = tuple(4 ** k for k in range(m))
        assert is_b3(a, ident)
        verify(a, ident, None, stats)
    int_n = stats["sets"]
    for n in list(range(2, 35)) + [37, 41]:
        mod = lambda x, n=n: x % n
        verify((), mod, range(n), stats)
        for m in range(1, 5):
            for tail in combinations(range(1, n), m - 1):
                a = (0,) + tail
                if is_b3(a, mod):
                    verify(a, mod, range(n), stats)
    stats["integer_sets"] = int_n
    stats["cyclic_sets"] = stats["sets"] - int_n
    print(json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    main()
