"""Check exact integer instances of the lifting and cyclotomic arguments."""
from hashlib import sha256
from math import gcd, prod
import json


def prime_factors(n):
    result = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def components(x, t):
    # For odd d these quotients are the values Phi_(2d)(x).
    values = {}
    for d in divisors(t):
        old = prod(values[h] for h in divisors(d) if h < d)
        value, remainder = divmod(x**d + 1, old)
        assert remainder == 0 and value > x - 1
        values[d] = value
    assert prod(values.values()) == x**t + 1
    assert next(iter(values.values())) % 4 == 2
    assert all(value % 2 for d, value in values.items() if d != 1)
    return values


def main():
    hits = 0
    for e in range(1, 513):
        for prime in prime_factors(e):
            if prime == 2:
                continue
            for b in range(2, 257):
                if pow(b, e, prime) == prime - 1:
                    assert pow(b, e, prime**2) == prime**2 - 1
                    hits += 1
    # Direct integer factorization tests of the distinct-prime and order conclusions.
    small = 0
    from sympy import factorint, n_order
    for b in (5, 9, 13, 17, 21, 25, 29, 33, 37, 41, 45, 49, 53):
        for a in (1, 2, 4):
            for t in (1, 3, 5, 7, 9, 15):
                if b**(a*t) > 10**19:
                    continue
                e = a*t
                values = components(b**a, t)
                total = (b**e+1)//2
                factors = factorint(total)
                if any(m > 1 for m in factors.values()):
                    continue
                assert gcd(e, total) == 1
                represented = {}
                for d, value in values.items():
                    represented[d] = set(factorint(value//2 if d == 1 else value))
                    assert represented[d]
                    for prime in represented[d]:
                        assert n_order(b, int(prime)) == 2*a*d
                assert set.union(*represented.values()) == set(factors)
                assert sum(map(len, represented.values())) == len(factors)
                assert len(factors) >= len(divisors(t))
                small += 1
    seeds = []
    for b, a in ((53, 2**18), (970157363036161, 128)):
        value = (b**a+1)//2
        raw = value.to_bytes((value.bit_length()+7)//8, 'big')
        assert value % 2 == 1 and value > 1 and (2*value) % b == 1
        seeds.append({'base': b, 'exponent': a, 'bits': value.bit_length(),
                      'odd_part_sha256_unsigned_big_endian': sha256(raw).hexdigest()})
    return {'base_range': [2, 256], 'exponent_range': [1, 512],
            'lifted_common_prime_cases': hits, 'fully_factored_profiles': small, 'seeds': seeds}


if __name__ == '__main__':
    print(json.dumps(main(), indent=2))
