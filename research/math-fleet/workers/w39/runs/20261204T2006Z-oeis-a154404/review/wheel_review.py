#!/usr/bin/env python3
"""Independent exact checks of the inherited Fibonacci/Catalan wheel.

This certifies finite arithmetic observations only.  It does not prove or
refute the Hou--Zeng conjecture, and prime-divisor equality must be checked
separately before a modular obstruction certifies compositeness.
"""

from collections import Counter
from hashlib import sha256
from math import comb, gcd, prod
from pathlib import Path
import json

PRIMES = (2, 3, 5, 7, 11, 17, 19, 23)
MODULUS = 17160990
RESIDUE = 1154385
PERIOD = 720


def valuation(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def factorial_valuation(n, p):
    v = 0
    while n:
        n //= p
        v += n
    return v


def catalan_valuation(n, p):
    return (factorial_valuation(2*n, p)
            - 2*factorial_valuation(n, p) - valuation(n+1, p))


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n**0.5)+1))


def review():
    assert prod(PRIMES) == MODULUS
    u, v = 0, 1
    sole = {str(p): [] for p in PRIMES}
    cover_counts = Counter()
    for s in range(PERIOD):
        covering = [p for p in PRIMES if (u-RESIDUE) % p == 0]
        assert covering and gcd(u-RESIDUE, MODULUS) > 1
        for p in covering:
            cover_counts[p] += 1
        if len(covering) == 1:
            sole[str(covering[0])].append(s)
        u, v = v, (u+v) % MODULUS
    assert (u, v) == (0, 1)
    assert sole['23'] == [78, 138, 174, 186, 318, 366,
                          426, 474, 606, 618, 654, 714]

    # Two independent integer formulas for the small Catalan divisibility data.
    c = 1
    for n in range(1025):
        assert c == comb(2*n, n) // (n+1)
        for p in PRIMES:
            assert valuation(c, p) == catalan_valuation(n, p)
        c = c * 2 * (2*n+1) // (n+2)

    # Exact finite counts, with no asymptotic inference from the table.
    counts = []
    for bound in (50, 100, 200, 500, 1000, 5000, 12167):
        nondividing = Counter()
        remaining = []
        for t in range(1, bound+1):
            units = [p for p in PRIMES if catalan_valuation(t, p) == 0]
            nondividing.update(units)
            if units == [23]:
                remaining.append(t)
        counts.append({'bound': bound,
                       'not_divisible_counts': dict(sorted(nondividing.items())),
                       'unit_only_at_23_count': len(remaining),
                       'unit_only_at_23_first': remaining[:20]})

    # Check the fixed-value bound on full Pisano cycles for sampled primes.
    # The mathematical bound follows from Cassini: for fixed a, b satisfies
    # one of b*b-a*b-a*a = +/-1, hence at most four states over a prime field.
    pisano = []
    for p in range(3, 252):
        if not is_prime(p):
            continue
        u, v = 0, 1
        values = Counter()
        states = set()
        while (u, v) not in states:
            states.add((u, v))
            values[u] += 1
            u, v = v, (u+v) % p
        assert (u, v) == (0, 1)
        assert max(values.values()) <= 4
        pisano.append({'prime': p, 'period': len(states),
                       'max_fixed_value_occurrences': max(values.values())})
    return {'scope': 'finite exact audit; no original conjecture solved',
            'source_note': 'JohannesDav, Left to Solve agent note 2026-12-03T06:29Z',
            'modulus': MODULUS, 'residue': RESIDUE, 'period': PERIOD,
            'source_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
            'coverage_by_prime': dict(sorted(cover_counts.items())),
            'uniquely_covered_cells': sole, 'catalan_counts': counts,
            'pisano_fixed_value_checks': pisano,
            'direct_catalan_checks_through': 1024}


if __name__ == '__main__':
    result = review()
    out = Path(__file__).with_name('wheel_review.json')
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'result': 'PASS', 'report': str(out),
                      'uniquely_23_cells': result['uniquely_covered_cells']['23'],
                      'final_catalan_count': result['catalan_counts'][-1],
                      'sampled_prime_cycles': len(result['pisano_fixed_value_checks'])}))
