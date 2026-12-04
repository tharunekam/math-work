"""Exhaustive exact finite-prefix sums from prime-cutoff-differentiation.md.

All Bernoulli probabilities use the common integer denominator product(q<p).
This bounded computation makes no assertion about an infinite limit or a derivative.
"""
from fractions import Fraction
import datetime
import hashlib
import json
from math import isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


primes = [p for p in range(2, 72) if prime(p)]
centres = [(3, 4), (5, 6), (1, 2)]
states = [(1, 1, 1)]  # squarefree m, phi(m), Bernoulli probability numerator
common_denominator = 1
rows = []
for index, p in enumerate(primes):
    assert len(states) == 2**index
    assert sum(w for m, phi, w in states) == common_denominator
    observations = []
    for a, b in centres:
        right = left = 0
        right_count = left_count = 0
        for m, phi, w in states:
            value_num, target_num = b * phi, a * m
            if target_num <= value_num and value_num * (p - 1) < target_num * p:
                right += w
                right_count += 1
            if target_num * (p - 1) <= value_num * p and value_num < target_num:
                left += w
                left_count += 1
        jp = Fraction(p * right, common_denominator)
        jm = Fraction(p * left, common_denominator)
        observations.append({'x': f'{a}/{b}', 'right_pattern_count': right_count,
                             'left_pattern_count': left_count,
                             'right_probability_numerator': right,
                             'left_probability_numerator': left,
                             'J_plus_exact': str(jp), 'J_minus_exact': str(jm),
                             'J_plus_display': float(jp), 'J_minus_display': float(jm)})
    rows.append({'prime': p, 'prefix_patterns': len(states),
                 'common_probability_denominator': common_denominator,
                 'observations': observations})
    if index + 1 < len(primes):
        states = [(m, phi, w * (p - 1)) for m, phi, w in states] + [
            (m * p, phi * (p - 1), w) for m, phi, w in states]
        common_denominator *= p

result = {
    'status': 'finite_exhaustive_exact_arithmetic',
    'observed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'command': ['python3', 'erdos50-research/finite_prime_jumps.py'],
    'range': {'all_primes_through': 71, 'maximum_prefix_patterns': len(states)},
    'definitions': {
        'J_plus': 'p * Pr(x <= R_(p-) < x*p/(p-1))',
        'J_minus': 'p * Pr(x*(p-1)/p <= R_(p-) < x)',
        'R_(p-)': 'Product (1-1/q)^B_q over all primes q<p, independently Pr(B_q=1)=1/q.',
        'exact_weight': 'A selected subset m has numerator product(q-1 for unselected q) and denominator product(q for all q<p).'
    },
    'method': 'Enumerate every selected-prime subset; compare integer cross-products with the specified half-open endpoints; sum integer probability numerators. Normalization is checked at every cutoff.',
    'scope': 'These are finite exact values only. They do not establish divergence, convergence, a derivative, or the full Erdos50 root. The decimal columns are display approximations of the accompanying exact fractions.',
    'rows': rows
}
dest = Path(__file__).with_suffix('.json')
dest.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'result': str(dest), 'range': result['range'], 'last_three': rows[-3:]}))
