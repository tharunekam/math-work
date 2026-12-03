#!/usr/bin/env python3
"""Targeted exact checks for the all-excess quadratic positivity bound.

The universal inequalities are proved in the accompanying report. This script
checks the fixed rational constants, local refinement moments, denominators,
and polynomial threshold arithmetic. It performs no excess-range scan and
does not claim independent peer review, Lean execution, or full positivity.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def factor(n):
    result = []
    p = 2
    while p*p <= n:
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        if exponent:
            result.append((p, exponent))
        p += 1
    if n > 1:
        result.append((n, 1))
    return result


def ones_present_moment(nonones):
    # The full tuple has an even number of parts and at least one one.
    # Evaluate the finite a=0,1 prime-power sum directly.
    counts = Counter(p for k in nonones for p, _ in factor(k))
    values = {p: F(p, p+1) * (1 + F((-1)**nu * (p-1)**nu, p))
              for p, nu in counts.items()}
    return prod(values.values(), start=F(1)), values


def denominator_without_ones(nonones):
    return prod(k**m * factorial(m) for k, m in Counter(nonones).items())


def main():
    # Per-part majorant: k=2,3 are equalities, k=4 is direct, and
    # for every k>=5 the majorant is >= its k=5 value >1.
    exceptional = []
    for k in [2, 3, 4]:
        actual = F(prod(p-1 for p, _ in factor(k) if p != 2), k)
        majorant = F(1, 2) * F(4, 3)**(k-2)
        assert actual <= majorant
        exceptional.append({'k': k, 'actual': str(actual),
                            'majorant': str(majorant)})
    assert F(1, 2)*F(4, 3)**3 == F(32, 27) > 1
    first_tail_term = F(3, 2)**3 / factorial(3)
    tail_ratio = F(3, 2)/4
    tail_bound = first_tail_term/(1-tail_ratio)
    assert first_tail_term == F(9, 16)
    assert tail_ratio == F(3, 8)
    assert tail_bound == F(9, 10)

    # Coefficientwise identity:
    # 9*(2*d^2-d+1)-16*d*(d-1) = 2*d^2+7*d+9.
    left_coefficients = [9, -9+16, 18-16]
    assert left_coefficients == [9, 7, 2]

    original = (6, 6, 6, 5, 5)
    assert sum(k-1 for k in original) == 23
    expected = {
        (6, 2, 5): F(-413, 72),
        (6, 3, 4): F(-35, 24),
        (5, 2, 4): F(-5, 72),
        (5, 3, 3): F(-29, 72),
    }
    original_moment, original_local = ones_present_moment(original)
    assert original_moment == F(-35, 24)
    refinements = []
    for k in sorted(set(original)):
        for a in range(2, (k+1)//2+1):
            b = k+1-a
            child = list(original)
            child.remove(k)
            child.extend([a, b])
            child.sort()
            actual, local = ones_present_moment(tuple(child))
            assert actual == expected[k, a, b] < 0
            assert sum(x-1 for x in child) == 23
            refinements.append({'replace': [k, 1], 'with': [a, b],
                'child_nonones': child, 'moment': str(actual),
                'local_factors': {str(p): str(v) for p, v in sorted(local.items())}})
    assert len(refinements) == 4

    positive_child = (6, 6, 5, 5, 2, 2, 4)
    positive_moment, positive_local = ones_present_moment(positive_child)
    assert positive_moment == F(49, 24)
    assert sum(k-1 for k in positive_child) == 23
    original_den = denominator_without_ones(original)
    positive_den = denominator_without_ones(positive_child)
    assert original_den == 64800 and positive_den == 115200
    ratio_constant = positive_moment/(-original_moment)*F(original_den, positive_den)
    assert ratio_constant == F(63, 80)
    assert ratio_constant*3*2-1 == F(149, 40) > 0

    result = {
        'status': 'PASS_TARGETED_EXACT_IDENTITIES',
        'repository_scope': 'tharunekam/open-math-agents',
        'per_part_exceptions': exceptional,
        'k_at_least_five_majorant_minimum': '32/27',
        'geometric_tail': {'first_term': str(first_tail_term),
                           'ratio_bound': str(tail_ratio), 'sum_bound': str(tail_bound)},
        'quadratic_threshold_polynomial_coefficients_ascending': left_coefficients,
        'obstruction': {'excess': 23, 'all_even_r_at_least': 24,
            'original_nonones': original, 'original_moment': str(original_moment),
            'original_local_factors': {str(p): str(v) for p, v in sorted(original_local.items())},
            'all_unordered_nontrivial_refinements': refinements},
        'two_step_compensation': {'all_even_r_at_least': 8,
            'positive_nonones': positive_child, 'positive_moment': str(positive_moment),
            'positive_local_factors': {str(p): str(v) for p, v in sorted(positive_local.items())},
            'original_denominator_without_ones': original_den,
            'positive_denominator_without_ones': positive_den,
            'positive_over_absolute_negative_ratio': '63/80 * (r-5)*(r-6)',
            'minimum_pair_bracket_for_even_r_ge_8': '149/40'},
        'script_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'range_scan_performed': False, 'independent_peer_review_claimed': False,
        'kernel_checked': False, 'full_wedge_or_catalog_positivity_claimed': False,
    }
    (HERE/'TARGETED_EXACT_RESULT.json').write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': result['status'], 'refinement_types': len(refinements),
                      'tail_bound': str(tail_bound), 'range_scan_performed': False}))


if __name__ == '__main__':
    main()
