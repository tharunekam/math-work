#!/usr/bin/env python3
"""Exact gcd regrouping checks, reusing the existing degree-2-through-32 table.

No new degree range is computed. A single already-tabulated degree (14) is
enumerated in the ordinary Euler-partition representation to check the bridge.
"""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from hashlib import sha256
from math import gcd, lcm, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# The canonical repository packet has sibling nonnegativity artifacts;
# the original workspace stores the recurrence packet at its root.
TABLE_CANDIDATES = [
    HERE.parent / 'sign-recurrence-review/inputs/GROUPED_PROBE.json',
    ROOT / 'sign-recurrence-review/inputs/GROUPED_PROBE.json',
]
TABLE = next((p for p in TABLE_CANDIDATES if p.is_file()), TABLE_CANDIDATES[0])
BASE_REPORT = HERE.parent / 'LOG_MOMENT_REDUCTION.md'


def primes_upto(n):
    return [p for p in range(2, n+1) if all(p%d for d in range(2, p))]


def prime_factors(n):
    out = []
    p = 2
    while p*p <= n:
        if n%p == 0:
            out.append(p)
            while n%p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def mu(n):
    ps = prime_factors(n)
    return 0 if any(n%(p*p) == 0 for p in ps) else (-1)**len(ps)


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for k in range(lo, n+1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def factor_coeff(nu, m):
    assert m > 0 and nu in (-1, 0, 1)
    return 1 if nu == -1 else (-1 if nu == 1 and m == 1 else 0)


def euler_weight(parts):
    counts = Counter(parts)
    G = reduce(gcd, counts)
    L = lcm(*counts)
    D = L//G
    if mu(D) == 0:
        return F(0)
    signs = {e:mu(L//e) for e in counts}
    A = sum(prod(factor_coeff(orientation*signs[e], m)
                 for e,m in counts.items()) for orientation in (-1,1))
    return F(A, 2*G*prod(p+1 for p in prime_factors(D)))


def main():
    raw = TABLE.read_bytes()
    table = json.loads(raw)
    assert table['range_inclusive'] == [2,32]
    ps = primes_upto(32)
    e = {1:F(0)}
    for row in table['records']:
        n = row['n']; t = row['total']
        e[n] = F(t['numerator'],t['denominator'])/(n*prod(p+1 for p in ps if p<=n))
    primitive = {n:sum((F(mu(g),g)*e[n//g] for g in range(1,n+1) if n%g==0),F(0))
                 for n in e}
    direct_groups = {}
    count = 0
    for parts in partitions(14):
        count += 1
        G = reduce(gcd, parts)
        weight = euler_weight(parts)
        direct_groups[G] = direct_groups.get(G,F(0)) + weight
        assert weight == euler_weight(tuple(k//G for k in parts))/G
    assert count == 135
    assert sum(direct_groups.values(),F(0)) == e[14] == F(61,288)
    assert all(value == primitive[14//g]/g for g,value in direct_groups.items())
    all_even = sum((value for g,value in direct_groups.items() if g%2==0),F(0))
    assert all_even == e[7]/2 == F(1,36)
    result = {
        'status':'PASS_EXACT_GCD_REGROUPING_CHECKS',
        'input_table':str(TABLE.relative_to(ROOT)),
        'input_table_sha256':sha256(raw).hexdigest(),
        'input_report_sha256':sha256(BASE_REPORT.read_bytes()).hexdigest(),
        'reused_input_range':[2,32],
        'new_coefficient_range_computed':False,
        'finite_primitive_transform_values':{str(n):str(value) for n,value in sorted(primitive.items())},
        'degree14_direct_euler_partitions':count,
        'degree14_gcd_groups':{str(g):str(value) for g,value in sorted(direct_groups.items())},
        'degree14_total':str(e[14]),
        'degree14_all_even_euler_group':str(all_even),
        'universal_positivity_claim':False,
        'kernel_checked':False,
    }
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
