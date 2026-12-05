"""Verify the cyclotomic order identity, sign bounds and explicit large progression."""
from itertools import combinations
from math import lcm, prod


def primes(n):
    result = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            result.append(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        result.append(n)
    return result


for n in range(8, 4097, 8):
    ps = primes(n)
    numerator = denominator = 1
    for k in range(len(ps)+1):
        for subset in combinations(ps, k):
            term = (1 << (n // prod(subset))) - 1
            if k % 2:
                denominator *= term
            else:
                numerator *= term
    cyclo, remainder = divmod(numerator, denominator)
    assert remainder == 0
    H = lcm(*[(1 << (n // p))-1 for p in ps])
    assert H*cyclo == (1 << n)-1
    phi = n // prod(ps) * prod(p-1 for p in ps)
    assert cyclo < 1 << (phi+1)
    assert (cyclo < 1 << phi) == (len(ps) % 2 == 0)
Nprimes = [p for p in range(3,80,2) if primes(p)==[p]]
N, phi = 8*prod(Nprimes), 4*prod(p-1 for p in Nprimes)
assert (N,phi,N-8*phi) == (12870579069362691631596338216520,
                           1601762809657577143114137600000,
                           56476592102074486683237416520)
print("512 direct cyclotomic and signed totient comparisons passed")
print(f"degree={N} phi={phi} degree_minus_eight_phi={N-8*phi}")
