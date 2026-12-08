"""Exact completion for the exceptional q<400 in the exponent-13 proof."""

from bisect import bisect_right
from math import isqrt


def primes_through(limit):
    candidate = bytearray(b"\1") * (limit + 1)
    candidate[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if candidate[p]:
            begin = p * p
            candidate[begin::p] = b"\0" * ((limit - begin) // p + 1)
    return [p for p, prime in enumerate(candidate) if prime]


def verify():
    assert 400**8 > 28**5 * 3**26
    assert 96 * 5 * (3 * 5 * 6)**6 < 7**18
    assert 32 * 9 * (3 * 9 * 10)**6 < 11**17
    primes = primes_through(2 * 400**2)
    euler_primes = [q for q in primes if q < 400 and q % 4 == 1]
    multipliers = prime_pairs = powers = candidates = 0
    solutions = []
    for q in euler_primes:
        euler_power = q**13
        euler_sum = (q * euler_power - 1) // (q - 1)
        for k in range(3, q, 2):
            multipliers += 1
            h = q - k - 1
            A = (k + 1) * euler_power
            B = k * euler_sum
            p_max = (2 * (k + 1) * (q - 1) - 1) // h
            start, stop = bisect_right(primes, k), bisect_right(primes, p_max)
            for idx in range(start, stop):
                p = primes[idx]
                if p == q:
                    continue
                prime_pairs += 1
                power = 1
                p2 = p * p
                for a in range(2, 17, 2):
                    powers += 1
                    power *= p2
                    local_sum = (power * p - 1) // (p - 1)
                    D = A * power - B * local_sum
                    if D <= 0:
                        continue
                    r, gap = divmod(A * power, D)
                    if gap == 0 or r <= p or r == q or r % 2 == 0:
                        continue
                    candidates += 1
                    numerator = B * local_sum + (k - 1) * (r - 1)
                    rb, rem = divmod(numerator, gap)
                    if rem or rb % (r * r):
                        continue
                    for b in range(2, 17, 2):
                        if r**b == rb:
                            solutions.append((k, q, p, a, r, b))
    print(f"{len(euler_primes)} Euler primes, {multipliers} multiplier pairs, "
          f"{prime_pairs} ordinary prime choices, {powers} even powers, "
          f"{candidates} candidate final bases, {len(solutions)} solutions.")
    assert not solutions, solutions


if __name__ == "__main__":
    verify()
