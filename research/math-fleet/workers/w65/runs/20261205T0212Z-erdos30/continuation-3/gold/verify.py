"""Enumerate translations of trace-one logarithm sets in characteristic two."""

from array import array
from collections import Counter
import json


def prime_factors(n):
    divisors = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            divisors.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        divisors.append(n)
    return divisors


def primitive_polynomial(degree):
    size = 1 << degree
    period = size - 1

    def multiply(a, b, modulus):
        value = 0
        while b:
            if b & 1:
                value ^= a
            b >>= 1
            a <<= 1
            if a & size:
                a ^= modulus
        return value

    def generator_power(exponent, modulus):
        value, base = 1, 2
        while exponent:
            if exponent & 1:
                value = multiply(value, base, modulus)
            base = multiply(base, base, modulus)
            exponent >>= 1
        return value

    divisors = prime_factors(period)
    for modulus in range(size + 1, 2 * size, 2):
        if modulus.bit_count() % 2 == 0:
            continue
        if generator_power(period, modulus) != 1:
            continue
        if all(generator_power(period // p, modulus) != 1 for p in divisors):
            return modulus
    raise AssertionError("no primitive polynomial")


def verify(degree):
    q = 1 << degree
    size = q * q
    period = size - 1
    modulus = primitive_polynomial(2 * degree)
    power = array("I")
    seen = bytearray(size)
    x = 1
    for _ in range(period):
        assert not seen[x]
        seen[x] = 1
        power.append(x)
        x <<= 1
        if x & size:
            x ^= modulus
    assert x == 1 and sum(seen) == period

    line = [i for i in range(period) if power[i] ^ power[i*q % period] == 1]
    assert len(line) == q
    intersections = bytearray(period)
    for x in line:
        for y in line:
            intersections[(y - 5*x) % period] += 1
    hist = dict(sorted(Counter(intersections).items()))
    predicted = {
        0: (2*q*q + q - 10) // 6,
        1: q*q // 2 - q + 2,
        2: 3*q // 2 - 2,
        3: (q - 2)**2 // 6,
    }
    assert hist == {k: count for k, count in predicted.items() if count}
    base_hist = dict(sorted(Counter(intersections[::q+1]).items()))
    assert base_hist == {k:v for k,v in {0:q//2-1, 2:q//2}.items() if v}
    return {"q":q, "period":period, "primitive_polynomial":hex(modulus),
            "verified_translations":period, "all_translations":hist,
            "base_field_scalars":base_hist}


if __name__ == "__main__":
    print(json.dumps([verify(e) for e in [1, 3, 5, 7, 9, 11]], indent=2))
