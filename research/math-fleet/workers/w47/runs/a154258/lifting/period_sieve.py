"""Certify a Pisano-period union bound for the A154258 modular obstruction."""
from math import gcd, isqrt, lcm
import json


def prime_table(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = b'\x00\x00'
    for d in range(2, isqrt(limit) + 1):
        if sieve[d]:
            sieve[d*d::d] = bytes((limit - d*d)//d + 1)
    return [p for p, prime in enumerate(sieve) if prime]


def fib_pair(index, modulus):
    a, b = 0, 1
    for bit in bin(index)[2:]:
        u = a * (2*b-a) % modulus
        v = (a*a + b*b) % modulus
        a, b = (u, v) if bit == '0' else (v, (u+v) % modulus)
    return a, b


def distinct_factors(n, small_primes):
    for p in small_primes:
        if p*p > n:
            break
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
    if n > 1:
        yield n


def period(p, small_primes):
    # This start is checked directly, so the calculation does not assume
    # a theoretical upper bound for the Pisano period.
    bound = 20 if p == 5 else (p-1 if pow(5, (p-1)//2, p) == 1 else 2*(p+1))
    assert fib_pair(bound, p) == (0, 1)
    value = bound
    factors = list(distinct_factors(bound, small_primes))
    for ell in factors:
        while value % ell == 0 and fib_pair(value//ell, p) == (0, 1):
            value //= ell
    assert all(fib_pair(value//ell, p) != (0, 1) for ell in factors if value % ell == 0)
    return value


def certificate(low=1_000_000, high=1_400_000):
    primes = prime_table(high)
    factors = [p for p in primes if p <= isqrt(2*(high+1))]
    scale = 10**9
    weight = 0
    count = 0
    shortest = high*5
    for p in primes:
        if p < low:
            continue
        orbit = period(p, factors)
        orbit //= gcd(orbit, 6)
        shortest = min(shortest, orbit)
        count += 1
        # Round upward individually. Each residue eliminates at most two positions.
        weight += (2*scale + orbit-1) // orbit
    assert weight < scale
    return dict(primes=count, low=low, high=high, minimum_orbit=shortest,
                upper_numerator=weight, denominator=scale)


def joint_lift():
    primes = prime_table(103)
    lengths = {p: period(p, primes) for p in primes if p != 2}
    stride = lcm(6, *(t for p, t in lengths.items() if p not in (79, 103)))
    lengths = {p: lengths[p] // gcd(lengths[p], stride) for p in (79, 103)}
    assert set(lengths.values()) == {13}
    return dict(stride=stride, restored_orbit_lengths=lengths, survivors_per_13_at_least=9)


if __name__ == '__main__':
    print(json.dumps({"interval": certificate(), "contiguous": joint_lift()}, indent=2))
