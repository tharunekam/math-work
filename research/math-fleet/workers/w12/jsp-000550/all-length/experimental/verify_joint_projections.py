#!/usr/bin/env python3
"""Direct checks of both joint-projection identities, including zero terms."""
import hashlib
import json
import math
from itertools import combinations_with_replacement
from pathlib import Path


def strip_small_primes(value, degree):
    for p in range(2, degree + 1):
        while value % p == 0:
            value //= p
    return value


def main():
    checks = zeros = small_excess = 0
    for s, t in ((1, 1), (1, 3), (2, 2), (2, 3)):
        degree = s * t
        for aa in combinations_with_replacement(range(1, 9), s):
            for bb in combinations_with_replacement(range(1, 9), t):
                true_g = math.gcd(math.lcm(*aa), math.lcm(*bb))
                content = math.prod(math.gcd(a, b) for a in aa for b in bb)
                for u0 in (-3, 0, 3):
                    ds = []
                    ps = []
                    for u in range(u0, u0 + degree + 1):
                        diffs = [abs(b - u * a) for a in aa for b in bb]
                        ds.append(math.lcm(*diffs))
                        ps.append(math.prod(diffs))
                    g = math.gcd(*ds)
                    f = math.gcd(*ps)
                    assert g and g % true_g == 0
                    assert strip_small_primes(g // true_g, degree) == 1
                    assert f and f % content == 0 and math.factorial(degree) % (f // content) == 0
                    checks += 1
                    zeros += 0 in ds
                    small_excess += g != true_g
    p = Path(__file__)
    print(json.dumps(dict(source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),
                          tests=checks, cases_with_zero_projection=zeros,
                          true_small_prime_excess=small_excess), indent=2))


if __name__ == '__main__':
    main()
