#!/usr/bin/env python3
"""Exact integer replay of a conditional repeated-53 successor-closure sieve.
No third-party dependencies. This is not a Lean checker receipt.

Supplementary support to the released finite endpoint scope of
sess-20261208-2237-8516, preserving its existing authorship and filings.
The hypotheses and CRT progressions are those of endpoint-exclusions/README.md.

For a factored unitary-perfect n with unique repeated odd prime 53,
each ordinary odd prime p dividing n contributes p+1 to the product 2*n.
Every odd prime factor of p+1 therefore divides n. Recursively collect
distinct ordinary primes, stopping at 2 and 53. The product of their
distinct successor components divides 2*n, so any odd prime d != 53
with total valuation >= 2 would force d^2 | n, a contradiction.
No assumption about existence or attainment of an actual n is made.

The strong pseudoprime test is used only negatively: a failed base is
a compositeness certificate. There is NO reliance on passing this test
implying primality. A row still under consideration is treated under
the theorem's hypothesis that q is prime. If q-1=2^s*u (u odd) and
A=53^(2^k) mod q, existence of odd t with A^t=-1 implies A^u=-1:
Fermat gives (A^u)^(2^s)=1; raising to odd t is invertible on this
2-power torsion group, and -1 has order 2. Thus a different residue
is a sound exclusion under the prime hypothesis. Every forced
descendant prime is certified by complete trial division, not by MR.

The previously verified least congruence primes and CRT strides give
q=base+step*j with j>=0. This replay covers all j=0..9999, including
both previously excluded first endpoints. Every row has a negative
compositeness test, an impossible seed residue, or a square-valuation
obstruction from its distinct forced successor components.

Observed local Python outputs:
{"counts": {"closure": 330, "composite": 9019, "seed": 651}, "level": 18, "next_possible": 88574316773377, "rows": 10000, "sha256": "4a8a7e64e4e3aa1c19d880b24d291c100bd1c3b2c37997251a9d682b7024ec94"}
{"counts": {"closure": 290, "composite": 9154, "seed": 556}, "level": 24, "next_possible": 5658717726965761, "rows": 10000, "sha256": "347bd1dee4e3e14bd05b82073ced66d636378e486e60c5d8ff3577d28579285b"}

In particular q=308017102849 has 25 | q+1. The other new arithmetic
minimum q=49261395836929 forces 13808651, whose successor is divisible
by 169. Both bounds therefore improve even without the broader sieve.
This is conditional exact arithmetic, not an official solution; a
Lean encoding of the whole finite certificate is still required.
"""
from collections import Counter
from hashlib import sha256
from math import isqrt, prod
from functools import lru_cache
from bisect import bisect_right
import json

LEVELS = [(18, 210817253377, 8836349952), (24, 3453757685761, 565526396928)]
ROWS = 10000
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)


def oddpart(n):
    while n % 2 == 0:
        n //= 2
    return n


def strong_composite_witness(n):
    d = oddpart(n - 1)
    s = ((n - 1) // d).bit_length() - 1
    for a in BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return a
    return None


def primes_up_to(n):
    sieve = bytearray(b'\1') * (n + 1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = b'\0' * (((n-p*p)//p)+1)
    return [i for i, bit in enumerate(sieve) if bit]


MAX_Q = max(base + step*(ROWS-1) for _, base, step in LEVELS)
TRIAL_LIMIT = isqrt((MAX_Q+1)//(2*53**2) + 1) + 1
PRIMES = primes_up_to(TRIAL_LIMIT)


@lru_cache(maxsize=None)
def factor_successor(p):
    n = p + 1
    m = n
    fs = Counter()
    # Every root satisfies 2*53^2 | q+1, so all remaining trial searches
    # (also those for descendants) are bounded by the common sieve.
    for d in (2, 53):
        while m % d == 0:
            m //= d
            fs[d] += 1
    assert m <= (MAX_Q+1)//(2*53**2) + 1
    for d in PRIMES:
        if d*d > m:
            break
        while m % d == 0:
            m //= d
            fs[d] += 1
    if m > 1:
        fs[m] += 1
    assert prod(d**e for d,e in fs.items()) == n
    # Check the primality of every forced factor by explicit trial division.
    for d in fs:
        assert isqrt(d) <= TRIAL_LIMIT
        assert all(d % r for r in PRIMES[:bisect_right(PRIMES, isqrt(d))])
    return sorted(fs.items())


def closure(q):
    pending = [q]
    edges = {}
    total = Counter()
    while pending:
        p = pending.pop()
        if p in (2, 53) or p in edges:
            continue
        fs = factor_successor(p)
        edges[p] = fs
        total.update(dict(fs))
        pending.extend(d for d, _ in fs if d not in (2, 53))
    bad = sorted((d,e) for d,e in total.items() if d not in (2,53) and e >= 2)
    return sorted(edges.items()), bad


def replay():
    for k, base, step in LEVELS:
        digest = sha256()
        counts = Counter()
        for j in range(ROWS):
            q = base + step*j
            assert q % (3*2**(k+2)) == 1 and (q+1) % (53**2) == 0
            witness = strong_composite_witness(q)
            if witness is not None:
                reason = ['composite', witness]
            else:
                u = oddpart(q-1)
                z = pow(pow(53, 2**k, q), u, q)
                if z != q-1:
                    reason = ['seed', u, z]
                else:
                    edges, bad = closure(q)
                    if not bad:
                        raise AssertionError(('unexcluded', k, j, q, edges))
                    reason = ['closure', edges, bad]
            counts[reason[0]] += 1
            digest.update((json.dumps([j,q,reason],separators=(',',':'))+'\n').encode())
        assert sum(counts.values()) == ROWS
        print(json.dumps({'level':k,'rows':ROWS,'counts':dict(sorted(counts.items())),
              'next_possible':base+step*ROWS,'sha256':digest.hexdigest()},sort_keys=True))


if __name__ == '__main__':
    replay()
