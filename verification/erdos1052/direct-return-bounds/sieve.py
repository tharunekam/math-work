"""Recompute the smallest prime q with q = 1 mod 3*2^(k+2) and 2809 | q+1."""
from math import gcd, isqrt


def least_factor(n):
    for d in range(2, isqrt(n) + 1):
        if n % d == 0:
            return d
    return n


def first_prime(k):
    modulus = 3 * 2 ** (k + 2)
    square = 53 ** 2
    assert gcd(modulus, square) == 1
    # Write q = 1 + modulus*x and solve modulus*x = -2 mod square.
    start = 1 + modulus * ((-2 * pow(modulus, -1, square)) % square)
    stride = modulus * square
    witnesses = []
    q = start
    while True:
        assert q % modulus == 1 and (q + 1) % square == 0
        d = least_factor(q)
        if d == q:
            return start, stride, witnesses, q
        witnesses.append(d)
        q += stride


if __name__ == "__main__":
    for k, expected in [(18, 210817253377), (24, 3453757685761)]:
        start, stride, witnesses, q = first_prime(k)
        assert q == expected
        print(f"k={k}, start={start}, stride={stride}, factors={witnesses}, first prime={q}")
