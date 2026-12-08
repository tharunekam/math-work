"""Exact thresholds for a failed primitive offset when 3,7,11,19,23,31 divide n."""
from itertools import product
from math import gcd, isqrt, prod
import json

PRIMES = (3, 7, 11, 19, 23, 31)
MODULUS = prod(PRIMES)
SHAPES = ((1, 1, 1), (4, 1, 2), (1, 4, 2))


def powers_mod(base, modulus):
    residues = {}
    value = 1 % modulus
    while value not in residues:
        residues[value] = len(residues)
        value = value * base % modulus
    return list(residues)


def norm_witness(r):
    for x in range(isqrt(r // 2) + 1):
        y = isqrt(r - x*x)
        if x*x + y*y == r:
            return x, y
    return None


def factor(r):
    result = []
    p = 2
    while p*p <= r:
        e = 0
        while r % p == 0:
            r //= p
            e += 1
        if e:
            result.append([p,e])
        p = 3 if p == 2 else p + 2
    if r > 1:
        result.append([r,1])
    return result


def verify():
    a, d = powers_mod(9, MODULUS), powers_mod(25, MODULUS)
    divisors = sorted(prod(p**e for p,e in zip(PRIMES, bits)) for bits in product([0,1], repeat=len(PRIMES)))
    records = []
    for u,v,k in SHAPES:
        by_residue = {}
        for i,x in enumerate(a):
            for j,y in enumerate(d):
                residue = (u*x+v*y) % MODULUS
                by_residue.setdefault(residue, (i,j))
        # An independent certificate for excluded nonnorms works with much smaller moduli.
        codes = {}
        for m in divisors:
            codes[m] = {(u*x+v*y) % m for x in powers_mod(9,m) for y in powers_mod(25,m)}
        r, step = (5,8) if k == 1 else (1,4)
        checked = represented = blocked = 0
        exceptional = []
        while True:
            target = (-k*r) % MODULUS
            w = norm_witness(r)
            facts = factor(r)
            norm_by_factors = all(p % 4 != 3 or e % 2 == 0 for p,e in facts)
            assert (w is not None) == norm_by_factors
            if not w and target in by_residue:
                i,j = by_residue[target]
                n = u*9**i + v*25**j + k*r
                assert n % MODULUS == 0 and n % 8 == 7
                assert any(p%4 == 3 and e%2 == 1 for p,e in factor(k*r))
                break
            if w:
                represented += 1
            else:
                m = next(m for m in divisors if (-k*r)%m not in codes[m])
                assert target not in by_residue
                blocked += 1
                if gcd(r,MODULUS) == 1:
                    exceptional.append(dict(r=r,modulus=m))
            checked += 1
            r += step
        records.append(dict(shape=[u,v,k],threshold=r,endpoint_exponents=[i,j],
                            endpoint_factors=facts,endpoint_input=str(n),candidates_below=checked,
                            explicit_norms=represented,excluded_offsets=blocked,
                            extra_moduli=exceptional,offset_residues=len(by_residue)))
    assert [row["threshold"] for row in records] == [6077,2773,8137]
    return dict(modulus=MODULUS,prime_divisors=PRIMES,orbit_lengths=[len(a),len(d)],shapes=records)


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
