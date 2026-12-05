"""Verify the first admissible 53-adic multiplicities of the cyclotomic groups."""
from fractions import Fraction
from math import prod


COMMON = {3, 5, 7, 13, 127, 211, 421}
EXTRAS = [
    {3301, 8191, 16381, 26407},
    {3391, 6781, 13567, 53887},
    {3391, 8191, 13567, 16381},
    {3391, 8191, 13567, 27127},
]
CENTRES = [Fraction(5, 4), Fraction(4, 5), Fraction(16, 13), Fraction(13, 16)]
TARGETS = [
    [76, 12696, 1866, 10906],
    [76, 12696, 1866, 29713],
    [37690, 31503, 1866, 67327],
    [76, 12696, 1866, 10906],
]


def groups(primes):
    result = [{p} for p in primes]
    for p in primes:
        for q in primes:
            if (p + 1) % q:
                continue
            a = next(s for s in result if p in s)
            b = next(s for s in result if q in s)
            if a != b:
                result.remove(b)
                a.update(b)
    return sorted(sorted(group) for group in result if 5 not in group)


def minima(primes, maximum):
    room = 2 / prod(Fraction(p + 1, p) for p in primes)
    x = Fraction(1, 4)
    factor = 1 / (1 - x**11 / (1-x*x))
    windows = [(c / factor, c * factor * room) for c in CENTRES]
    assert all(1 < low < high < 2 if c > 1 else Fraction(1, 2) < low < high < 1
               for c, (low, high) in zip(CENTRES, windows))
    first = [None] * len(windows)
    power = 1
    for t in range(maximum + 1):
        bits = power.bit_length()
        for i, (low, high) in enumerate(windows):
            if first[i] is not None:
                continue
            # Only one dyadic shift can lie in an interval contained in (1,2) or (1/2,1).
            shift = bits - 1 if CENTRES[i] > 1 else bits
            if (low.numerator << shift <= power * low.denominator and
                    power * high.denominator <= high.numerator << shift):
                first[i] = t
        if all(t is not None for t in first):
            break
        power *= 53
    return room, first


def main():
    from json import dumps
    rows = []
    for extra, expected in zip(EXTRAS, TARGETS):
        core = COMMON | extra
        room, first = minima(core, max(expected))
        assert first == expected
        components = groups(core)
        assert len(components) <= 6
        rows.append(dict(extra=sorted(extra), components=components,
                         room=[room.numerator, room.denominator], first=first))
    assert (2**5 - 6) * min(min(r['first'][1], r['first'][3]) for r in rows) == 283556
    assert 283556 > 262144
    print(dumps(rows, indent=2))


if __name__ == '__main__':
    main()
