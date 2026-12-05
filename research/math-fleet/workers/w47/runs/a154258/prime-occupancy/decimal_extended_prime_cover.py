"""Check the extended smooth-modulus criteria with early-exit coverage tables."""
from math import gcd

from decimal_extra_prime_cover import PERIODS, primality, residues

EXTENDED_PERIODS = PERIODS + (
    (839, 838),
    (877, 1756),
    (977, 652),
    (997, 1996),
    (1019, 1018),
    (1093, 2188),
    (1153, 2308),
    (1213, 2428),
    (1319, 1318),
    (1453, 2908),
    (1511, 302),
    (1579, 526),
    (1619, 1618),
    (1657, 3316),
    (1699, 566),
    (1873, 3748),
    (1877, 1252),
    (1933, 3868),
    (1949, 1948),
    (1979, 1978),
    (2017, 4036),
    (2099, 2098),
    (2137, 4276),
    (2333, 1556),
    (2459, 2458),
    (2473, 4948),
    (2557, 5116),
    (2579, 2578),
    (2593, 5188),
    (2659, 886),
    (2777, 1852),
    (2797, 5596),
    (2819, 2818),
    (2857, 5716),
    (2879, 2878),
    (2917, 5836),
    (2999, 2998),
    (3119, 3118),
    (3217, 6436),
    (3253, 6508),
    (3517, 7036),
    (3557, 2372),
    (3733, 7468),
)


def coverage(p, period, two_part):
    values = residues(p, period + 2)
    assert values[period:] == [0, 1]
    assert all(values[i:i+2] != [0, 1] for i in range(1, period))
    lifted = residues(p * p, 2 * period)
    unit = [(lifted[i + period] - lifted[i]) % (p * p) for i in range(period)]
    assert all(v % p == 0 for v in unit)
    worst = 0
    for ordinary_class in range(0, two_part, 2):
        for square_class in range(two_part):
            squares = [values[t] ** 2 % p for t in range(square_class, period, two_part)]
            covered = bytearray(p)
            covered_count = rows = 0
            for s in range(ordinary_class, period, two_part):
                if not unit[s]:
                    continue
                rows += 1
                for square in squares:
                    residue = (values[s] + square) % p
                    if not covered[residue]:
                        covered[residue] = 1
                        covered_count += 1
                if covered_count == p:
                    break
            assert covered_count == p, (p, ordinary_class, square_class)
            worst = max(worst, rows)
    return worst


def main():
    assert len(EXTENDED_PERIODS) == 62
    assert len({p for p, _ in EXTENDED_PERIODS}) == 62
    odd_parts = 1
    print("p T two_part odd_part maximum_rows_until_complete")
    for p, period in EXTENDED_PERIODS:
        assert primality(p)
        two_part = period & -period
        odd = period // two_part
        assert two_part in (2, 4)
        assert gcd(odd, 30 * odd_parts) == 1
        assert all(period % ell for ell, _ in EXTENDED_PERIODS)
        odd_parts *= odd
        worst = coverage(p, period, two_part)
        print(p, period, two_part, odd, worst)
    print("all 62 local tests passed")


if __name__ == "__main__":
    main()
