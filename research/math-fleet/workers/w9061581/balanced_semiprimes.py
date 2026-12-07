"""Exact finite checks for balanced semiprime candidates in OEIS A226014."""

from math import gcd


def odd_part(n):
    return n // (n & -n)


def cycle_length(n):
    """First positive return of t -> odd_part(t+n) from 1."""
    t = 1
    steps = 0
    while True:
        t = odd_part(t + n)
        steps += 1
        if t == 1:
            return steps


def odd_orbit_count(n):
    """Return ord_n(2), the number of odd residues, and the reflection flag."""
    r = 1
    order = count = 0
    reflected = False
    while True:
        count += r % 2
        reflected |= r == n - 1
        order += 1
        r = 2 * r % n
        if r == 1:
            return order, count, reflected


def check_orbits():
    for n in range(3, 2002, 2):
        order, count, reflected = odd_orbit_count(n)
        assert cycle_length(n) == count
        assert ((2**order - 1) // n).bit_count() == count
        if reflected:
            assert order == 2 * count


def balanced_scan(max_h, max_reduced_factor):
    counts = {"pairs": 0, "base10": 0, "both_bases": 0, "reflected": 0}
    survivors = []
    for h in range(2, max_h + 1):
        power = 1 << h
        for u in range(1, max_reduced_factor + 1, 2):
            # Integrality requires v = 2^h mod u. Retain odd v > u.
            v0 = power % u
            if v0 % 2 == 0:
                v0 += u
            if v0 <= u:
                v0 += 2 * u
            for v in range(v0, max_reduced_factor + 1, 2 * u):
                if gcd(u, v) != 1 or power % v != u:
                    continue
                g, rem = divmod(power - u - v, u * v)
                assert not rem
                if g < 2 or g % 2:
                    continue
                p, q = g * u + 1, g * v + 1
                if p % 5 == 0 or q % 5 == 0:
                    continue
                counts["pairs"] += 1
                if pow(10, g, p) != 1 or pow(10, g, q) != 1:
                    continue
                counts["base10"] += 1
                if pow(2, g, p) != 1 or pow(2, g, q) != 1:
                    continue
                counts["both_bases"] += 1
                # Repeated squaring from the odd part detects simultaneous -1.
                e = odd_part(g)
                a, b = pow(2, e, p), pow(2, e, q)
                while a != 1 and b != 1:
                    if a == p - 1 and b == q - 1:
                        counts["reflected"] += 1
                        survivors.append((h, u, v, g, p, q))
                        break
                    a, b = a * a % p, b * b % q
    return counts, survivors


if __name__ == "__main__":
    check_orbits()
    counts, survivors = balanced_scan(300, 18_000)
    print("Cycle/orbit/binary identities checked for all 1,000 odd n from 3 to 2,001.")
    print(counts)
    print("Survivors:", survivors)
