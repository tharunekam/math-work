"""Jacobi tests for two distinct decimal jump sizes. No integer factor table is needed."""
from fractions import Fraction
from itertools import combinations, product
from math import gcd
import json

PAIRS = tuple(combinations(range(1, 10), 2))


def support(div3, div7, char3, char7):
    possible = []
    for a, b in PAIRS:
        g = gcd(a, b)
        A, B = a // g, b // g
        remove3 = div3 and g % 3 == 0
        if (div3 and not remove3 and (A * B) % 3 == 0) or (div7 and (A * B) % 7 == 0):
            continue
        # Characters modulo s/gcd(s,g). For two distinct digits the only odd
        # prime of s that their gcd can contain is 3. Its own character at 10 is +1.
        minus = 1 if remove3 else -1
        chars = {2: -1 if remove3 else 1, 5: -1 if remove3 else 1,
                 3: minus * char3, 7: minus * char7 * (-1 if remove3 else 1)}
        test = minus
        t = A * B
        for p in (2, 3, 5, 7):
            while t % p == 0:
                test *= chars[p]
                t //= p
        assert t == 1
        if test == 1:
            possible.append((a, b))
    return set(possible)


def width_data(w):
    u = w
    e = 0
    while u % 3 == 0:
        e += 1
        u //= 3
    char3 = 1 if u % 3 == 1 else -1
    if w % 6:
        return bool(e % 2), False, char3, (1 if (pow(3, w, 7) - 1) % 7 in (1, 2, 4) else -1)
    u = w // 6
    f = 0
    while u % 7 == 0:
        f += 1
        u //= 7
    return bool(e % 2), f % 2 == 0, char3, (1 if u % 7 in (1, 2, 4) else -1)


def density():
    histogram = {}
    table = []
    aggregate = set()
    for e, pe in ((0, Fraction(2, 3)), (1, Fraction(1, 4)), (2, Fraction(1, 12))):
        for odd, char3 in product((False, True), (1, -1)):
            if e == 0 or odd:
                mod3 = 0 if e else (1 if char3 == 1 else 2)
                mod6 = next(j for j in range(6) if j % 2 == int(odd) and j % 3 == mod3)
                choices = [(False, (1 if (pow(3, mod6, 7)-1) % 7 in (1, 2, 4) else -1), Fraction(1))]
            else:
                choices = [(ram, ch, p/2) for ram, p in ((True, Fraction(7, 8)), (False, Fraction(1, 8))) for ch in (1,-1)]
            for div7, char7, p in choices:
                pairs = support(e == 1, div7, char3, char7)
                aggregate |= pairs
                weight = pe*p/4
                histogram[len(pairs)] = histogram.get(len(pairs), Fraction(0)) + weight
                table.append([e, int(odd), char3, int(div7), char7, str(weight), sorted(pairs)])
    assert sum(histogram.values()) == 1
    return dict(density_no_unequal_pair=str(histogram[0]), universally_excluded=sorted(set(PAIRS)-aggregate),
                distribution={str(k): str(v) for k,v in sorted(histogram.items())}, states=table)


if __name__ == "__main__":
    print(json.dumps(density(), indent=2))
