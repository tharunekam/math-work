"""A periodic sieve for the Mersenne alternative of OEIS A226014."""
from math import gcd
from math import isqrt

PERIOD = 720720
DIVISORS = [5, 7, 23, 31, 43, 71, 73, 79, 89, 127, 151, 911, 2731, 8191]


def order(a, modulus):
    if modulus == 1:
        return 1
    assert gcd(a, modulus) == 1
    residue = 1
    for k in range(1, modulus + 1):
        residue = residue * a % modulus
        if residue == 1:
            return k
    raise AssertionError((a, modulus))


def sieve():
    remaining = bytearray([1]) * PERIOD
    for q in DIVISORS:
        assert all(q % j for j in range(2, isqrt(q) + 1))
        d = order(2, q)
        assert PERIOD % d == 0
        if q == 5:
            t, h, unconditional = 0, 1, True
        else:
            t = order(10, q)
            odd = t // (t & -t)
            h = order(2, odd)
            unconditional = t % 4 == 0
        assert unconditional or PERIOD % h == 0
        rejected = 0
        for j in range(0, PERIOD, d):
            if remaining[j] and (unconditional or (j - 1) % h != 0):
                remaining[j] = 0
                rejected += 1
        print(q, d, t, h, rejected)
    return remaining


if __name__ == "__main__":
    remaining = sieve()
    assert sum(remaining) == 287880
    for exponent in range(2, 513):
        if not remaining[exponent]:
            n = (1 << exponent) - 1
            assert pow(10, n - 1, n) != 1
    print("Surviving residue classes:", sum(remaining), "of", PERIOD)
    print("Excluded residue classes:", PERIOD - sum(remaining))
    print("Excluded exponents 2 through 512 checked against direct modular powers.")
