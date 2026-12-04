"""Verify the exact wheel cells and count Catalan rows escaping that wheel."""

from math import comb, gcd, prod


PRIMES = (2, 3, 5, 7, 11, 17, 19, 23)
MODULUS = prod(PRIMES)
RESIDUE = 1154385
PERIOD = 720


def restricted_digits(limit, prime):
    numbers = [0]
    place = 1
    while place <= limit:
        lower = numbers.copy()
        for digit in range(1, (prime + 1) // 2):
            numbers.extend(place * digit + x for x in lower if place * digit + x <= limit)
        place *= prime
    return numbers


def unit_catalans(limit, prime):
    if prime == 2:
        return {(1 << k) - 1 for k in range((limit + 1).bit_length())}
    digits = restricted_digits(limit + 1, prime)
    ordinary = {t for t in digits if t <= limit and (t + 1) % prime}
    trailing = {u - 1 for u in digits if u and u % prime == 0}
    return ordinary | trailing


def main():
    a, b = 0, 1
    unique = []
    even_uncovered = []
    for s in range(PERIOD):
        common = gcd(RESIDUE - a, MODULUS)
        assert common > 1
        if common == 23:
            unique.append(s)
        if gcd(RESIDUE + MODULUS // 2 - a, MODULUS) == 1:
            even_uncovered.append(s)
        a, b = b, (a + b) % MODULUS
    assert (a, b) == (0, 1)
    assert unique == [78, 138, 174, 186, 318, 366, 426, 474, 606, 618, 654, 714]
    assert len(even_uncovered) == 102 and 7 in even_uncovered
    print("Unique 23-witness indices modulo 720:", unique)
    print("Uncovered indices for the even lift:", len(even_uncovered))
    for p in PRIMES:
        exact = {t for t in range(513) if comb(2 * t, t) // (t + 1) % p}
        assert unit_catalans(512, p) == exact
    for limit in (100, 1000, 10000, 100000, 1000000):
        survivors = unit_catalans(limit, 23)
        units = len(survivors)
        for p in PRIMES[:-1]:
            survivors.difference_update(unit_catalans(limit, p))
        print(limit, units, len(survivors))


if __name__ == "__main__":
    main()
