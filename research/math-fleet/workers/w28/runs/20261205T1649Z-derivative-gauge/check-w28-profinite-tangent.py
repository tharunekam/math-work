"""Exact rational finite checks for the profinite endpoint and tangent model."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, prod
from collections import Counter
import json


def prime(n):
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def factors(n):
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0:
                return []
            out.append(p)
        p += 1
    if n > 1:
        out.append(n)
    return out


def model_check():
    x, delta = F(3, 5), F(1, 4)
    marked = (41, 53, 61, 73, 89, 97)
    candidate_triples = list(combinations([p for p in range(3, 41) if prime(p) and p % 4 == 3], 3))
    used, cylinders = set(), []
    for p in marked:
        base_weight = F(prod(q-1 for q in range(2, p*p+1) if prime(q)),
                        prod(q for q in range(2, p*p+1) if prime(q)))
        for sign, divisor in ((1, 1), (-1, 3)):
            triple = min((s for s in candidate_triples if s not in used),
                         key=lambda s: abs(prod(s) - 8*p/(x*divisor)))
            used.add(triple)
            a = prod(triple)
            phi = prod(q-1 for q in triple)
            source = x*(p-delta)/(p-delta-1) if sign == 1 else x*(1-F(1,p))
            child = source*(1-F(1,p))
            w0, w1 = base_weight/phi, base_weight/(phi*(p-1))
            assert w1/w0 == F(1,p-1)
            assert w1/(w1+w0) == F(1,p)
            if sign == 1:
                assert source/(source-x) == p-delta
                assert child-x == x*delta/(p*(p-delta-1))
                assert a*p*(child-x) == delta*a*(source-x)
            for selected in (set(triple), set(triple) | {p}):
                for z, old in cylinders:
                    common = min(p*p, z)
                    assert {q for q in old if q <= common} != {q for q in selected if q <= common}
                cylinders.append((p*p, selected))
    integral = ((F(7,10)-F(1,2))/4 + F(7,10)**2-F(1,2)**2)/F(5,4)
    assert integral == F(29,125) and 1-F(21,10)*integral == F(641,1250)
    return {"cylinders": len(cylinders), "disjoint_pairs": len(cylinders)*(len(cylinders)-1)//2,
            "signed_gap": str(1-F(21,10)*integral)}


def profinite_check():
    count, has_prime, has_both, tests = 0, 0, 0, 0
    for scale in (8, 16, 32, 64, 128):
        for x in (F(1,2), F(3,5), F(3,4), F(37,53), F(29,41), F(4,5)):
            data = []
            for a in range(2, scale*scale+1):
                fs = factors(a)
                if not fs:
                    continue
                phi = prod(q-1 for q in fs)
                r = F(phi, a)
                if r <= x:
                    continue
                q = r/(r-x)
                n = q.numerator//q.denominator + 1
                if not (scale <= n < 2*scale and fs[-1] < n):
                    continue
                b = n-q
                # A rational test weight on the same unsmoothed endpoint.
                weight = 1/((phi-x*a)*b)
                assert b > 0 and a*n*(r*(1-F(1,n))-x) == (phi-x*a)*b
                data.append((n, weight))
            if not data:
                continue
            actual = sum(w for n, w in data if prime(n))
            total = sum(w for n, w in data)
            tests += 1
            has_prime += actual > 0
            has_both += 0 < actual < total
            for mod in (2, 6, 30, 210):
                residues = Counter()
                for n, w in data:
                    residues[n%mod] += w
                theta = F(sum(gcd(i, mod) == 1 for i in range(mod)), mod)
                sieve = sum(w for n, w in residues.items() if gcd(n, mod) == 1)
                fourier_energy = mod*sum(w*w for w in residues.values())-total**2
                assert actual <= sieve
                assert (sieve-theta*total)**2 <= theta*(1-theta)*fourier_energy
                count += 1
    assert has_both >= 10
    return {"parent_cases": tests, "arithmetic_mixtures": count,
            "positive_prime_cases": has_prime, "prime_and_composite_controls": has_both}


print(json.dumps({"model": model_check(), "profinite": profinite_check()}, sort_keys=True))
