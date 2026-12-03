"""Exact rational exponent certificates for the proposed carry-count roots.

This certifies comparisons of algebraic numbers with rational powers. It does
not by itself prove a window-counting theorem or any endpoint existence.
"""
import hashlib
import json
import math
from pathlib import Path

PRIMES = (2, 3, 5, 7, 11, 13, 17)

def compare_power(prime, numerator, denominator):
    # lambda^2 = h*lambda + b, with lambda the positive root.
    h, b = (1, 1) if prime == 2 else ((prime - 1) // 2, prime)
    a, c = 0, 1
    for _ in range(denominator):
        a, c = h * a + c, b * a
    target = prime ** numerator
    q = target - c
    assert a > 0 and q > 0
    discriminant_test = q * q - h * a * q - b * a * a
    # q/a > 0 > the negative root, so the sign determines which side
    # of the positive root q/a occupies. Thus it compares target and lambda^denominator.
    assert discriminant_test != 0
    direction = 'less' if discriminant_test > 0 else 'greater'
    root = (h + math.sqrt(h * h + 4 * b)) / 2
    return {
        'prime': prime, 'minimal_polynomial': [1, -h, -b],
        'rational_exponent': [numerator, denominator],
        'lambda_power_relation': {'a': str(a), 'c': str(c),
                                  'meaning': 'lambda^denominator = a*lambda+c'},
        'target': str(target), 'q_positive': str(q),
        'quadratic_test': str(discriminant_test),
        'lambda_power_vs_prime_power': direction,
        'exponent_approximation_diagnostic_only': math.log(root) / math.log(prime),
    }

upper = [compare_power(p, 201, 250) for p in PRIMES]
assert all(x['lambda_power_vs_prime_power'] == 'less' for x in upper)
separation = [compare_power(p, 803, 1000) for p in PRIMES]
assert all(x['lambda_power_vs_prime_power'] == 'less' for x in separation[:-1])
assert separation[-1]['lambda_power_vs_prime_power'] == 'greater'
report = {
    'status': 'PASS_exact_integer_certificates_for_algebraic_root_comparisons',
    'scope': 'Conditional arithmetic input for a counting theorem, not a proof of that theorem.',
    'cutoff': 'The checked governor transfer pays primes p>=L; for L=19 only p<19 enter this exceptional set.',
    'conclusions': [
        'For every prime p<19, log_p(lambda_p)<201/250=0.804.',
        'For p<17 these exponents are below803/1000; the p=17 exponent is above803/1000.',
        'The maximum over primes p<19 is exactly log_17(4+sqrt(33)), lying strictly between0.803 and0.804.',
    ],
    'method': 'Integer recurrence and exact sign of q^2-h*a*q-b*a^2; floating values are display diagnostics only.',
    'upper_bound_certificates': upper,
    'maximum_separation_certificates': separation,
}
path = Path(__file__).with_name('SMALL_PRIME_GROWTH_EXACT_CERTIFICATES.json')
path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'certificate_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
                  'diagnostic_exponents': {x['prime']: x['exponent_approximation_diagnostic_only'] for x in upper},
                  'comparisons_verified': len(upper) + len(separation)}))
