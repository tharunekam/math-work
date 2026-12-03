#!/usr/bin/env python3
"""Exact arithmetic certificates for a uniform positive fixed-excess strip.

The finite tail certificates prove infinitely many even cycle counts via
the polynomial Newton identity proved in POSITIVE_STRIP_EXTENSION.md.
No floating-point arithmetic, network access, remote writes, or Lean claim.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import factorial
from pathlib import Path
import json
import sys

BASE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(BASE))
from fixed_excess_certificates import (  # noqa: E402
    check_frozen_sources, explicit_excess_coefficients, coefficients_top,
    first_even_above,
)
from explore_groups import cycle_contribution  # noqa: E402


def falling(x: int, s: int) -> int:
    """x falling s for the nonnegative integers used in this certificate."""
    answer = 1
    for j in range(s):
        answer *= x - j
    return answer


def evaluate(coefficients: dict[int, Fraction], r: int) -> Fraction:
    return sum((b * falling(r, s) for s, b in coefficients.items()), Fraction(0))


def newton_coefficients(values: list[Fraction]) -> list[Fraction]:
    """Delta^j f(0), the coefficients of binomial(t,j), exactly."""
    current = list(values)
    answer = []
    while current:
        answer.append(current[0])
        current = [b - a for a, b in zip(current, current[1:])]
    return answer


def certify_delta(delta: int) -> dict:
    coefficients, patterns = explicit_excess_coefficients(delta)
    assert coefficients[delta] == coefficients_top(delta)
    r0 = first_even_above(delta)
    # This is a polynomial identity certificate, not a sampling inference.
    evaluations = [evaluate(coefficients, r0 + 2*t) for t in range(delta + 1)]
    newton = newton_coefficients(evaluations)
    tail_passes = newton[0] > 0 and all(x >= 0 for x in newton)

    # An actual no-one partition exists only at r=s. All other contributions
    # are already covered by B, because the original partition has a one.
    corrections = defaultdict(Fraction)
    correction_rows = []
    no_one_count = 0
    for pattern in patterns:
        s = pattern['s']
        if s < 2 or s % 2:
            continue
        actual = cycle_contribution(tuple(pattern['nonone_parts']))
        generic = Fraction(pattern['weight'])
        correction = actual - generic
        corrections[s] += correction
        no_one_count += 1
        if correction:
            correction_rows.append({
                'r': s, 'parts': pattern['nonone_parts'],
                'generic_weight': str(generic), 'actual_weight': str(actual),
                'correction': str(correction),
            })

    boundary = []
    for r in range(2, r0, 2):
        generic = sum((b / factorial(r-s) for s, b in coefficients.items()
                       if s <= r), Fraction(0))
        actual = generic + corrections[r]
        boundary.append({
            'r': r, 'n': r+delta, 'generic_Q': str(generic),
            'no_one_correction': str(corrections[r]), 'actual_Q': str(actual),
            'strictly_positive': actual > 0,
        })
    boundary_passes = all(row['strictly_positive'] for row in boundary)
    return {
        'delta': delta, 'partition_count': len(patterns),
        'B': {str(s): str(b) for s, b in sorted(coefficients.items())},
        'r0': r0,
        'tail_polynomial_values': [str(x) for x in evaluations],
        'newton_binomial_coefficients': [str(x) for x in newton],
        'tail_certificate_passes': tail_passes,
        'tail_all_coefficients_strictly_positive': all(x > 0 for x in newton),
        'boundary_values': boundary,
        'boundary_certificate_passes': boundary_passes,
        'actual_no_one_partitions_checked': no_one_count,
        'nonzero_no_one_corrections': correction_rows,
        'uniform_delta_certified': tail_passes and boundary_passes,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-excess', type=int, default=30)
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('strip_certificate.json'))
    args = parser.parse_args()
    assert args.max_excess >= 1
    check_frozen_sources()
    rows = []
    for delta in range(1, args.max_excess + 1):
        row = certify_delta(delta)
        rows.append(row)
        print(json.dumps({
            'delta': delta, 'partitions': row['partition_count'],
            'r0': row['r0'], 'tail_passes': row['tail_certificate_passes'],
            'boundary_passes': row['boundary_certificate_passes'],
            'negative_newton_indices': [j for j, x in enumerate(
                row['newton_binomial_coefficients']) if Fraction(x) < 0],
            'nonpositive_boundary': [x for x in row['boundary_values']
                                     if not x['strictly_positive']],
        }), flush=True)
    strip_end = 0
    for row in rows:
        if not row['uniform_delta_certified']:
            break
        strip_end = row['delta']
    helpers = ['fixed_excess_certificates.py', 'explore_groups.py',
               'certificates.py', 'FIXED_EXCESS_DIAGONALS.md',
               'LOG_MOMENT_REDUCTION.md']
    report = {
        'schema_version': 1,
        'repository_scope': 'tharunekam/open-math-agents',
        'status': 'PASS' if strip_end == args.max_excess else 'PARTIAL',
        'method': 'Exact Newton/binomial tail certificates plus actual finite boundary coefficients',
        'requested_max_excess': args.max_excess,
        'certified_uniform_strip': [0, strip_end],
        'cycle_count_scope': 'Every even integer r >= 2, n = r + delta',
        'zero_excess_identity': 'Q_(r,r) = 1/r! for every even r >= 2',
        'complete_catalog_positive_indices': [2, strip_end+4],
        'catalog_corollary_uses_unconditional_quadratic_positivity': True,
        'kernel_verified': False,
        'full_catalog_nonnegativity_claimed': False,
        'source_sha256': {name: sha256((BASE/name).read_bytes()).hexdigest()
                          for name in helpers},
        'generator_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'partition_enumerations': sum(x['partition_count'] for x in rows),
        'actual_no_one_partitions_checked': sum(x['actual_no_one_partitions_checked'] for x in rows),
        'boundary_coefficients': sum(len(x['boundary_values']) for x in rows),
        'newton_coefficients': sum(len(x['newton_binomial_coefficients']) for x in rows),
        'rows': rows,
    }
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')
    print(json.dumps({k: report[k] for k in [
        'status', 'certified_uniform_strip', 'partition_enumerations',
        'actual_no_one_partitions_checked', 'boundary_coefficients',
        'newton_coefficients']}), flush=True)


if __name__ == '__main__':
    main()
