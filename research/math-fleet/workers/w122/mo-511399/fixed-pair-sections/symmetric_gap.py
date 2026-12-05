"""Enumerate symmetric pairs with specified consecutive half-gap endpoints.

Dependencies: Python 3.10+ and SymPy. Example: python symmetric_gap.py 1 500.
"""
import argparse
import json
from itertools import product
from math import isqrt, prod

from sympy import divisors, factorint, sqrt_mod


def norm_abscissae(discriminant, norm, maximum):
    """Return all positive ordinates m with m² - discriminant*z² = norm and 0 < z."""
    if discriminant == 1:
        for small in divisors(norm):
            small = int(small)
            large = norm // small
            if small < large and (small + large) % 2 == 0:
                m = (small + large) // 2
                if m <= maximum:
                    yield m
        return

    # Write m=g*x, z=g*y with gcd(x,y)=1. For each g²|norm enumerate
    # the roots r²=discriminant modulo norm/g² by the Chinese remainder theorem.
    choices = []
    for prime, exponent in factorint(norm).items():
        prime, exponent = int(prime), int(exponent)
        local = []
        for j in range(1 + exponent // 2):
            modulus = prime ** (exponent - 2*j)
            roots = [0] if modulus == 1 else sqrt_mod(discriminant, modulus, all_roots=True)
            local.extend((prime**j, modulus, int(root)) for root in roots)
        choices.append(local)
    y_bound = isqrt(max(0, maximum**2 - norm) // discriminant)
    sqrt_floor = isqrt(discriminant)
    for factors in product(*choices):
        g = prod(row[0] for row in factors)
        root, modulus = 0, 1
        for _, part, residue in factors:
            if part > 1:
                root += modulus * ((residue - root) * pow(modulus, -1, part) % part)
                modulus *= part
        assert g*g*modulus == norm and (root*root - discriminant) % modulus == 0

        # Enumerate convergents to (sqrt(discriminant)-root)/modulus.
        p, q = -root, modulus
        previous_num, num, previous_den, den = 0, 1, 1, 0
        while True:
            quotient = (p + sqrt_floor + int(q < 0)) // q
            previous_num, num = num, quotient*num + previous_num
            previous_den, den = den, quotient*den + previous_den
            if den > y_bound // g:
                break
            x = modulus*num + root*den
            if den > 0 and 0 < x*g <= maximum and x*x - discriminant*den*den == modulus:
                yield g*x
            p = quotient*q - p
            assert (discriminant - p*p) % q == 0
            q = (discriminant - p*p) // q


def verify(first, last):
    branches = norms = exact_tests = 0
    hits = []
    largest = 0
    # Half-gap one has X=m² and m⁴ < m⁴+4 < (m²+1)² for m≥2.
    for k in range(max(2, first), last + 1):
        radicands = [1]
        primes = [int(p) for p in factorint(k) if p % 4 == 1]
        if k % 2:
            primes.append(2)
        for p in primes:
            radicands += [p * t for t in radicands]
        norm = k*k - 1
        maximum = (3*k**4 + 10*k*k + 6) // 4
        for t in radicands:
            branches += 1
            for m in norm_abscissae(t, norm, maximum):
                norms += 1
                if m <= k:
                    continue
                x = m*m - norm
                assert x % t == 0 and isqrt(x // t)**2 * t == x
                largest = max(largest, m)
                exact_tests += 1
                rhs = t * (x*x + 4*k*k)
                if isqrt(rhs)**2 == rhs:
                    hits.append([str(m-k), str(m+k)])
    return dict(first=first, last=last, branches=branches, norms=norms,
                exact=exact_tests, hits=hits, largest=str(largest))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int)
    parser.add_argument("last", type=int)
    args = parser.parse_args()
    if not 1 <= args.first <= args.last:
        parser.error("Expected positive inclusive half-gap endpoints.")
    for start in range(args.first, args.last + 1, 500):
        print(json.dumps(verify(start, min(start+499, args.last)), separators=(",", ":")), flush=True)
