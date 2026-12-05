"""Replay the exact compatible exponents and their unconditional unit density."""
from fractions import Fraction
from functools import reduce
from itertools import combinations
from math import gcd, lcm


def primes(n):
    result = set()
    p = 2
    while p*p <= n:
        if n % p == 0:
            result.add(p)
            while n % p == 0:
                n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        result.add(n)
    return result


def unit_count(moduli):
    joint = lcm(*moduli)
    result = joint
    for p in set.union(*(primes(m) for m in moduli)):
        result = result // p * (p-1)
    return result


def field_orders(degrees):
    return [(1 << k)-1 for k in degrees]


def inverse_orbit(k):
    M = (1 << k)-1
    return {(-(1 << j)) % M for j in range(k)}


for k, overlap, expected in [(36,12,577), (60,20,33793)]:
    bl = 1 + (1 << (k//2)) + (1 << (k//4))
    modulus = (1 << overlap)-1
    assert bl % modulus == expected
    assert expected.bit_count() == 3 and overlap-1 > 3
    assert bl % modulus not in inverse_orbit(overlap)
    assert pow(bl, -1, modulus) not in inverse_orbit(overlap)

for degrees in [(40,48), (36,40,48), (36,40,48,60)]:
    moduli = field_orders(degrees)
    joint = lcm(*moduli)
    period = lcm(*degrees)
    lifted = {(-pow(2,j,joint)) % joint for j in range(period)}
    assert len(lifted) == period
    assert all({r % m for r in lifted} == inverse_orbit(k) for k,m in zip(degrees,moduli))
    print(degrees, period, joint, Fraction(len(lifted), unit_count(moduli)))

extra = [14,22,34,38]
counts = [13,21,33,37]
additional_moduli = field_orders(extra)
assert all(gcd(x,y)==3 for x,y in combinations([joint,*additional_moduli],2))
allowed = period
for n, orbits in zip(extra, counts):
    allowed *= (n//2)*orbits
N = lcm(period,*extra)
total_units = unit_count([*moduli,*additional_moduli])
ratio = Fraction(allowed,total_units)
assert N == 17907120 and allowed == 5969034030960
assert ratio == Fraction(481,7100437977618846305769716812977900173376186482688000000000000)
print("joint field degree",N,"compatible unit residues",allowed,"density",ratio)
