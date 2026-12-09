"""Compute and check primitive local Beal models at a specified prime exponent."""
from math import gcd, isqrt

def model(modulus: int, p: int) -> tuple[int, int, int]:
    if modulus <= 0 or p < 113 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
        raise ValueError("Choose a positive modulus and a prime exponent at least 113")
    a, b = 1, 16530 * modulus
    for q in (2, 3):
        while b % q == 0:
            a, b = a * q, b // q
    e = next(e for e in (2, 4, 6, 8) if e * p % 5 == 4)
    v = 2 ** e
    x, y = (2755 * b) ** 2, v ** p
    c = x ** 5 + y ** 3
    u = pow(p, -1, a // 3)
    za, zb = pow(c, u, a), v ** 3
    z = zb + b * ((za - zb) * pow(b, -1, a) % a)
    assert x > 0 and y > 0 and z > 0
    assert gcd(x, y) == gcd(x, z) == gcd(y, z) == gcd(x, 6) == 1
    assert c % modulus == pow(z, p, modulus)
    assert x % 5 == 0 and x ** 5 % 3125 == 0 and y % 5 and z % 5
    assert y % 3 and z % 3 and z % 2 == 1
    assert x * y % 29 == 0 and (y % 11 == 0 or x % 19 == 0)
    assert y ** 4 % 25 == 11
    return x, y, z

if __name__ == "__main__":
    import json
    from pathlib import Path
    receipt = json.loads(Path(__file__).with_name("fixed-prime-examples.json").read_text())
    for p in receipt["primes"]:
        for m in receipt["moduli"]:
            model(int(m), p)
    print(receipt["distinct_prime_modulus_pairs"], "primitive models confirmed")
