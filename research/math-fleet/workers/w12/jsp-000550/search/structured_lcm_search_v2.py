#!/usr/bin/env python3
"""Counterexample search for JSP-000550 / Erdos 677.

This is a candidate generator, not a proof of the universal conjecture.
It searches centered polynomial coincidences using exact continued-fraction
prefixes of algebraic roots. Every reported collision is checked by Python's
arbitrary-precision gcd/lcm, including the original disjointness condition.

For k=5 write x=n+3, y=m+3. A collision implies
  a*y*(y*y-1)*(y*y-4) = b*x*(x*x-1)*(x*x-4)
for coprime a<b with a*b dividing lcm(1,...,5)/5 = 12.
Writing x=d*q, y=d*p turns this into a quadratic in z=d*d.
Thus each rational direction p/q is checked for ALL positive integral scales d.
The direction list is bounded, and therefore a negative output is not a proof.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
from time import perf_counter

from sympy import divisors, integer_nthroot


def exact_root_interval(a: int, b: int, k: int, digits: int):
    scale = 10 ** digits
    floor_root = int(integer_nthroot(b * scale ** k // a, k)[0])
    assert a * floor_root ** k <= b * scale ** k
    assert b * scale ** k < a * (floor_root + 1) ** k
    return Fraction(floor_root, scale), Fraction(floor_root + 1, scale)


def common_cf(lo: Fraction, hi: Fraction):
    """Return only CF terms forced by both exact rational root bounds."""
    out = []
    while True:
        t = lo.numerator // lo.denominator
        if t != hi.numerator // hi.denominator:
            break
        out.append(t)
        lo -= t
        hi -= t
        if lo <= 0:
            break
        lo, hi = 1 / hi, 1 / lo
    return out


def ratios(k):
    Q = math.lcm(*range(1, k + 1)) // k
    divs = [int(d) for d in divisors(Q)]
    return [(a, b) for a in divs for b in divs
            if a < b and math.gcd(a, b) == 1 and Q % (a * b) == 0]


def directions(cf, coefficient_limit, max_denominator):
    """Bounded neighborhoods of adjacent exact CF convergents.

    This intentionally makes no claim that the neighborhood covers every
    possible rational approximation at the selected denominator bound.
    """
    seen = set()
    pm2, pm1, qm2, qm1 = 0, 1, 1, 0
    for c in cf:
        p, q = c * pm1 + pm2, c * qm1 + qm2
        for u in range(-coefficient_limit, coefficient_limit + 1):
            for v in range(-coefficient_limit, coefficient_limit + 1):
                if not (u or v):
                    continue
                pp, qq = u * p + v * pm1, u * q + v * qm1
                if qq <= 0 or pp <= qq:
                    continue
                g = math.gcd(pp, qq)
                pp //= g
                qq //= g
                if qq > max_denominator or (pp, qq) in seen:
                    continue
                seen.add((pp, qq))
                yield pp, qq
        pm2, pm1, qm2, qm1 = pm1, p, qm1, q


def length_five_scales(a, b, p, q):
    # A*z^2 + B*z + C = 0, where z=d^2.
    A = a * p ** 5 - b * q ** 5
    B = -5 * (a * p ** 3 - b * q ** 3)
    C = 4 * (a * p - b * q)
    if A == 0:
        if B == 0:
            return []
        nums = [(-C, B)]
    else:
        disc = B * B - 4 * A * C
        if disc < 0:
            return []
        root = math.isqrt(disc)
        if root * root != disc:
            return []
        nums = [(-B + root, 2 * A), (-B - root, 2 * A)]
    scales = []
    for num, den in nums:
        if den and num % den == 0:
            z = num // den
            if z > 0:
                d = math.isqrt(z)
                if d * d == z:
                    scales.append(d)
    return sorted(set(scales))


def centered_poly(t, k):
    # All lengths use x=2*n+k+1, so x has parity k+1.
    return math.prod(t + 2 * j - k - 1 for j in range(1, k + 1))


def general_scales(a, b, p, q, k):
    """At most one scale above the positive/disjoint threshold.

    For p>q and d*q>k-1, the ratio of the two centered products strictly
    decreases with d to (p/q)^k, by pairing the +/- roots. Doubling and binary
    search therefore check every integral scale in this rational direction.
    """
    if a * p ** k >= b * q ** k:
        return []
    low = max((k + 1 + q - 1) // q, (2 * k + p - q - 1) // (p - q), 1)
    def f(d):
        return a * centered_poly(d * p, k) - b * centered_poly(d * q, k)
    if f(low) < 0:
        return []
    high = low
    while f(high) > 0:
        high *= 2
    while low < high:
        mid = (low + high) // 2
        if f(mid) <= 0:
            high = mid
        else:
            low = mid + 1
    return [low] if f(low) == 0 else []


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--length', type=int, default=5)
    ap.add_argument('--digits', type=int, default=150)
    ap.add_argument('--coefficients', type=int, default=12)
    ap.add_argument('--denominator-digits', type=int, default=60)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    k = args.length
    started = datetime.now(timezone.utc).isoformat()
    t0 = perf_counter()
    report = dict(problem='JSP-000550 / Erdos 677', method='centered-polynomial CF directions',
                  complete_conjecture_proof=False, negative_result_scope='only generated rational directions; all positive disjoint integral scales in each direction',
                  started=started, parameters=vars(args) | {'out': str(args.out)}, ratios=[],
                  exact_polynomial_solutions=[], raw_scale_solutions=[], counterexamples=[])
    for a, b in ratios(k):
        lo, hi = exact_root_interval(a, b, k, args.digits)
        cf = common_cf(lo, hi)
        stats = dict(a=a, b=b, cf_terms=len(cf), directions=0, below_root=0,
                     square_discriminants_with_scale=0)
        for p, q in directions(cf, args.coefficients, 10 ** args.denominator_digits):
            stats['directions'] += 1
            if a * p ** k >= b * q ** k:
                continue
            stats['below_root'] += 1
            scales = length_five_scales(a, b, p, q) if k == 5 else general_scales(a, b, p, q, k)
            if scales:
                stats['square_discriminants_with_scale'] += 1
            for d in scales:
                if k == 5:
                    n, m = d * q - 3, d * p - 3
                else:
                    if (d * q - k - 1) % 2 or (d * p - k - 1) % 2:
                        continue
                    n, m = (d * q - k - 1) // 2, (d * p - k - 1) // 2
                report['raw_scale_solutions'].append(dict(k=k,a=a,b=b,p=str(p),q=str(q),d=str(d),n=str(n),m=str(m),disjoint=n>=0 and m>=n+k))
                if n < 0 or m < n + k:
                    continue
                left = math.lcm(*range(n + 1, n + k + 1))
                right = math.lcm(*range(m + 1, m + k + 1))
                record = dict(k=k, n=str(n), m=str(m), a=a, b=b, p=str(p), q=str(q), d=str(d),
                              lcm_left=str(left), lcm_right=str(right), equal=left == right)
                report['exact_polynomial_solutions'].append(record)
                if left == right:
                    report['counterexamples'].append(record)
                    print('COUNTEREXAMPLE ' + json.dumps(record), flush=True)
        report['ratios'].append(stats)
        print(json.dumps(stats), flush=True)
    report['elapsed_seconds'] = perf_counter() - t0
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['ended'] = datetime.now(timezone.utc).isoformat()
    args.out.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'done':True, 'counterexamples':len(report['counterexamples']),
                      'polynomial_solutions':len(report['exact_polynomial_solutions']),
                      'seconds':report['elapsed_seconds']}), flush=True)


if __name__ == '__main__':
    main()
