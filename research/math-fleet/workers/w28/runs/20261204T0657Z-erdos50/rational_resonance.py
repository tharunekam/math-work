"""Exact finite stress test for a proposed reciprocal-defect contraction at x=3/4.

This verifies finite arithmetic examples only. It does not compute F or a derivative,
and does not assert infinitely many prime-pair extensions.
"""
import datetime
from fractions import Fraction
import hashlib
import json
from math import isqrt, prod
from pathlib import Path


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def divisors(n):
    pairs = []
    for v in range(1, isqrt(n) + 1):
        if n % v == 0:
            pairs.append((v, n // v))
    return pairs


def totient_from_distinct_primes(primes):
    assert len(set(primes)) == len(primes)
    assert all(is_prime(p) for p in primes)
    return prod(primes), prod(p - 1 for p in primes)


rows = []
for primes in [[], [5], [5, 17], [5, 17, 257]]:
    m, phi = totient_from_distinct_primes(primes)
    n = 4 * phi
    assert n - 3 * m == 1
    c = n * (n - 1) + 1
    extensions = []
    for v, w in divisors(c):
        q, p = n + v, n + w
        if p != q and min(p, q) > max(primes, default=1) and is_prime(p) and is_prime(q):
            child_m, child_phi = totient_from_distinct_primes(primes + [q, p])
            assert 4 * child_phi - 3 * child_m == 1
            extensions.append({'v': v, 'w': w, 'q': q, 'p': p,
                               'child_m': child_m, 'child_phi': child_phi,
                               'child_defect': 1})
    rows.append({'prefix_primes': primes, 'm': m, 'phi': phi, 'N': n,
                 'factor_target': c, 'all_divisor_pairs': divisors(c),
                 'prime_pair_extensions': extensions})

m, phi = totient_from_distinct_primes([5, 17, 353])
p = 929
assert is_prime(p)
k = 4 * phi - 3 * m
child_m, child_phi = totient_from_distinct_primes([5, 17, 353, p])
child_k = 4 * child_phi - 3 * child_m
a = Fraction(4 * phi, k)
new_a = Fraction(4 * child_phi, child_k)
assert k == 97 and child_k == 1
assert p - a == Fraction(1, 97)
assert 1 < a and p < new_a < a**3
result = {
    'observed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'finite_exact_arithmetic_check',
    'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    'command': ['python3', 'erdos50-research/rational_resonance.py'],
    'prime_verification': 'Trial division by every odd integer through the integer square root, with separate handling of 2.',
    'family_scope': 'Four specified defect-one prefixes only; all positive divisor pairs for each specified N(N-1)+1 are checked.',
    'rows': rows,
    'resonance': {
        'x': '3/4', 'parent_primes': [5, 17, 353], 'm': m, 'phi': phi,
        'defect': k, 'A': str(a), 'fresh_prime': p, 'gap': str(p-a),
        'child_m': child_m, 'child_phi': child_phi, 'child_defect': child_k,
        'child_A': str(new_a), 'exact_inequality': '1 < A; p < child_A < A^3',
        'weight_ratio_lower_bound': '97/3',
        'weight_definition': 'W=1/(defect*log(A)); strict lower bound follows from monotonicity of log and log(A^3)=3*log(A).'
    },
    'limitations': ['No asymptotic infinite-family claim at fixed rational x.',
                    'No estimate for the sum of weights over the actual conditional parent ensemble.',
                    'No calculation or proof of a derivative of the totient distribution.',
                    'This is a finite exact Python calculation, not a Lean or official root verdict.']
}
dest = Path(__file__).with_suffix('.json')
dest.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'certificate': str(dest), 'resonance': result['resonance'],
                  'extension_counts': [len(row['prime_pair_extensions']) for row in rows]}))
