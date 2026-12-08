"""Construct a binary norm followed by a prescribed number of non-norms."""
from hashlib import sha256
from math import gcd, isqrt
import json


def next_inert(after):
    for p in range(after + 1, 10**9):
        if p % 4 == 3 and all(p % d for d in range(3, isqrt(p) + 1, 2)):
            return p
    raise ValueError("prime search exceeded the example range")


def local_pair(i, p):
    # x^2+y^2 = p-i mod p^2. At least one coordinate is a unit.
    squares = {v*v % p:v for v in range(p)}
    for x in range(1, p):
        if (y := squares.get((-i-x*x) % p)) is not None:
            delta = (p-i-x*x-y*y) // p
            lift = (delta * pow(2*x, -1, p)) % p
            return x + p*lift, y
    raise AssertionError("nonzero first coordinate after swapping coordinates")


def extend(current, new_residue, m, coprime_modulus):
    return current + m * (((new_residue-current)*pow(m, -1, coprime_modulus)) % coprime_modulus)


def construct(length, x_class, y_class, modulus, prior):
    prime = max(length, prior, 3)
    x, y, period = x_class % modulus, y_class % modulus, modulus
    primes = []
    for i in range(1, length+1):
        prime = next_inert(prime)
        while gcd(modulus, prime) != 1:
            prime = next_inert(prime)
        a, b = local_pair(i, prime)
        x = extend(x, a, period, prime**2)
        y = extend(y, b, period, prime**2)
        period *= prime**2
        primes.append(prime)
    return x,y,period,primes


def example(target, x_class, y_class):
    x,y,period,primes=construct(target,x_class,y_class,8,59)
    for k in (0,1,4):
        u=(x+k*period)**2+y*y
        n=u+target
        assert n % 8 == 7 and n>target
        assert all((u+i)%(p*p)==p for i,p in enumerate(primes,1))
    compact = f"{x},{y},{period}," + ",".join(map(str,primes))
    return {'prescribed_least_offset':target, 'x':str(x), 'y':str(y), 'x_step':str(period),
            'n_decimal_digits_at_k_zero':len(str(x*x+y*y+target)),
            'inert_primes_for_successive_gaps':primes, 'certificate_sha256':sha256(compact.encode()).hexdigest()}


if __name__ == '__main__':
    print(json.dumps([example(4+25,1,1), example(9**2+25,1,2)],indent=2))
