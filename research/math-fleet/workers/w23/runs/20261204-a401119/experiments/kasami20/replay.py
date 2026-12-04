#!/usr/bin/env python3
"""Replay the GF(2^20) Kasami obstruction in the order-25 cyclotomic model."""
import json

DEGREE = 20
MODULUS = sum(1 << i for i in (0, 5, 10, 15, 20))
MASK = (1 << DEGREE) - 1

def mul(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x >> DEGREE:
            x ^= MODULUS
    return result

def power(x, n):
    result = 1
    while n:
        if n & 1:
            result = mul(result, x)
        x = mul(x, x)
        n >>= 1
    return result

def gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a

def main():
    # Rabin's irreducibility test: degree 20 has prime divisors 2 and 5.
    z = 2
    assert power(z, 1 << 20) == z
    for index in (20 // 2, 20 // 5):
        assert gcd(power(z, 1 << index) ^ z, MODULUS) == 1
    assert power(z, 25) == 1 and power(z, 5) != 1
    b = (1 << 0) | (1 << 15)
    assert power(b, 16) == b
    rows = []
    for k, x in ((2, 49730), (6, 41348)):
        d = (1 << (2*k)) - (1 << k) + 1
        assert power(x + 1, d) ^ power(x, d) == b and not x & 1
        assert power(x, 16) != x
        fiber = set()
        y = x
        for _ in range(5):
            fiber.update((y, y ^ 1))
            y = power(y, 16)
        assert y == x and len(fiber) == 10
        assert all(power(y ^ 1, d) ^ power(y, d) == b for y in fiber)
        rows.append(dict(k=k, d=d, x=x, x16=power(x,16), output=b,
                         x_d=power(x,d), x_plus_one_d=power(x^1,d),
                         ten_witnesses=sorted(fiber)))
    residues = {}
    for k in (2, 6, 14, 18):
        d = ((1 << (2*k)) - (1 << k) + 1) % MASK
        j = k if k < 10 else 20-k
        f = 0 if k < 10 else (2*k) % 20
        assert ((1 << f)*((1 << (2*j)) - (1 << j) + 1)) % MASK == d
        residues[k] = [d, j, f]
    print(json.dumps(dict(model="F2[z]/(z^20+z^15+z^10+z^5+1)", rows=rows,
                          residue_representative_shift=residues), indent=2))

if __name__ == "__main__":
    main()
