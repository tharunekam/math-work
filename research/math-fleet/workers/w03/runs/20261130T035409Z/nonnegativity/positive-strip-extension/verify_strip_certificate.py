#!/usr/bin/env python3
"""Verify the exact finite data behind the positive-strip theorem.

This standalone verifier uses no project arithmetic imports. It enumerates
excess partitions by descending part, computes local moments as explicit
prime-power Ramanujan sums, and checks the Newton identity coefficientwise
in the ordinary power basis, rather than recomputing forward differences.
This is reproducible arithmetic verification, not an independent peer review
or Lean kernel check.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import json


def descending_partitions(n: int, upper: int | None = None):
    if n == 0:
        yield ()
        return
    for first in range(min(n, n if upper is None else upper), 0, -1):
        for rest in descending_partitions(n-first, first):
            yield (first,) + rest


@lru_cache(None)
def factor(n: int) -> tuple[tuple[int, int], ...]:
    answer = []
    for candidate in range(2, n+1):
        if n == 1:
            break
        exponent = 0
        while n % candidate == 0:
            exponent += 1
            n //= candidate
        if exponent:
            answer.append((candidate, exponent))
    return tuple(answer)


def prime_power_ramanujan(p: int, a: int, valuation: int) -> int:
    if a == 0:
        return 1
    if a <= valuation:
        return (p-1) * p**(a-1)
    if a == valuation+1:
        return -p**(a-1)
    return 0


def finite_local_moment(parts: tuple[int, ...]) -> Fraction:
    """Use the finite prime-power sum, not the closed J_p formula."""
    assert len(parts) >= 2 and len(parts) % 2 == 0
    values = [dict(factor(k)) for k in parts]
    primes = set().union(*(v.keys() for v in values))
    answer = Fraction(1)
    for p in primes:
        valuations = [v.get(p, 0) for v in values]
        local = sum((Fraction(prod(prime_power_ramanujan(p, a, v)
                                   for v in valuations), p**a)
                     for a in range(min(valuations)+2)), Fraction(0))
        answer *= Fraction(p, p+1) * local
    return answer


def nonone_denominator(parts: tuple[int, ...]) -> int:
    return prod(k**m * factorial(m) for k, m in Counter(parts).items())


def times_linear(poly: list[Fraction], constant: int,
                 linear: int) -> list[Fraction]:
    answer = [Fraction(0)] * (len(poly)+1)
    for k, coefficient in enumerate(poly):
        answer[k] += constant * coefficient
        answer[k+1] += linear * coefficient
    return answer


def verify_polynomial_identity(B: dict[int, Fraction], r0: int,
                               newton: list[Fraction]) -> None:
    degree = len(newton)-1
    lhs = [Fraction(0)] * (degree+1)
    falling_r = [Fraction(1)]
    for s in range(1, degree+1):
        falling_r = times_linear(falling_r, r0-(s-1), 2)
        for k, coefficient in enumerate(falling_r):
            lhs[k] += B[s] * coefficient
    rhs = [Fraction(0)] * (degree+1)
    falling_t = [Fraction(1)]
    for j in range(degree+1):
        for k, coefficient in enumerate(falling_t):
            rhs[k] += newton[j] * coefficient / factorial(j)
        falling_t = times_linear(falling_t, -j, 1)
    assert lhs == rhs, ('ordinary polynomial coefficients differ', r0)


def verify_row(row: dict) -> dict:
    delta, r0 = row['delta'], row['r0']
    assert r0 == delta + (2 if delta % 2 == 0 else 1)
    assert r0 > delta and r0 % 2 == 0
    B = defaultdict(Fraction)
    no_ones = defaultdict(Fraction)
    count = 0
    actual_no_one_count = 0
    for excess in descending_partitions(delta):
        parts = tuple(x+1 for x in excess)
        s = len(parts)
        # Pad to an even tuple with at least one 1; this invokes only the
        # direct finite local sum and is independent of the closed W formula.
        padding = (1,) if s % 2 else (1, 1)
        denominator = nonone_denominator(parts)
        B[s] += finite_local_moment(parts+padding) / denominator
        if s % 2 == 0:
            no_ones[s] += finite_local_moment(parts) / denominator
            actual_no_one_count += 1
        count += 1
    claimed_B = {int(s): Fraction(b) for s, b in row['B'].items()}
    assert dict(B) == claimed_B
    assert count == row['partition_count']
    assert actual_no_one_count == row['actual_no_one_partitions_checked']
    assert B[delta] == Fraction(1, (3 if delta % 2 else 1) *
                               2**delta * factorial(delta))
    newton = [Fraction(x) for x in row['newton_binomial_coefficients']]
    assert len(newton) == delta+1
    verify_polynomial_identity(dict(B), r0, newton)
    assert all(x > 0 for x in newton)
    assert newton[-1] == Fraction(1, 3 if delta % 2 else 1)

    boundaries = row['boundary_values']
    assert [x['r'] for x in boundaries] == list(range(2, r0, 2))
    for boundary in boundaries:
        r = boundary['r']
        # All s<r patterns have a one. The no-one stratum s=r is evaluated
        # separately as an actual moment, never as the generic B stratum.
        Q = sum((b / factorial(r-s) for s, b in B.items() if s < r),
                no_ones[r])
        correction = no_ones[r] - B[r]
        assert Q == Fraction(boundary['actual_Q']) > 0
        assert correction == Fraction(boundary['no_one_correction'])
        assert boundary['n'] == r+delta
        assert Q-correction == Fraction(boundary['generic_Q'])
    return {'delta': delta, 'partitions': count, 'r0': r0,
            'polynomial_identity_exact': True,
            'strictly_positive_newton_coefficients': len(newton),
            'strictly_positive_actual_boundaries': len(boundaries)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', nargs='?', type=Path,
                        default=Path(__file__).with_name('strip_certificate.json'))
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('verification_result.json'))
    args = parser.parse_args()
    certificate_bytes = args.certificate.read_bytes()
    certificate = json.loads(certificate_bytes)
    D = certificate['requested_max_excess']
    assert certificate['certified_uniform_strip'] == [0, D]
    assert [row['delta'] for row in certificate['rows']] == list(range(1, D+1))
    results = []
    for row in certificate['rows']:
        results.append(verify_row(row))
        print(json.dumps(results[-1]), flush=True)
    result = {
        'status': 'PASS', 'repository_scope': 'tharunekam/open-math-agents',
        'certificate_sha256': sha256(certificate_bytes).hexdigest(),
        'verifier_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'uniform_strip': [0, D], 'cycle_counts': 'Every even integer r >= 2',
        'complete_catalog_positive_indices_using_quadratic_theorem': [2, D+4],
        'arithmetic': 'Exact arbitrary-precision integers and fractions only',
        'method': 'Distinct partition enumeration, finite prime-power local sums, and ordinary-basis polynomial equality',
        'independent_peer_review_claimed': False,
        'kernel_verification_claimed': False,
        'rows': results,
    }
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps({key: result[key] for key in [
        'status', 'uniform_strip', 'complete_catalog_positive_indices_using_quadratic_theorem',
        'certificate_sha256']}), flush=True)


if __name__ == '__main__':
    main()
