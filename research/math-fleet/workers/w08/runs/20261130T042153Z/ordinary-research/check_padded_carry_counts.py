"""Independent exact check: padded-word recurrence versus factorial valuations.

The enumerator uses Legendre's finite factorial sums, not digit carry states.
It checks the precisely stated ambient-cube count, including binary edge cases.
Finite agreement supplements the ordinary proof and is not a universal proof.
"""
from pathlib import Path
import hashlib
import json

PRIMES = (2, 3, 5, 7, 11, 13, 17)
CAP = 200_000

def factorial_valuation(n, p):
    result = 0
    while n:
        n //= p
        result += n
    return result

def integer_valuation(n, p):
    result = 0
    while n % p == 0:
        n //= p
        result += 1
    return result

records = []
enumerated_multiples = 0
for p in PRIMES:
    powers = [1, p]
    while powers[-1] * p <= CAP:
        powers.append(powers[-1] * p)
    maximum_d = len(powers) - 1
    a = [0] * (maximum_d + 1)
    if p == 2:
        a[2] = 1
        for m in range(3, maximum_d + 1):
            a[m] = a[m - 1] + a[m - 2]
    else:
        h = (p - 1) // 2
        a[1], a[2] = h, h * (h + 2)
        for m in range(3, maximum_d + 1):
            a[m] = h * a[m - 1] + p * a[m - 2]
    observed = {1: 0}
    endpoints = {powers[d] - p: d for d in range(2, maximum_d + 1)}
    failures = 0
    for n in range(p, powers[-1], p):
        enumerated_multiples += 1
        numerator = factorial_valuation(2 * n, p) - 2 * factorial_valuation(n, p)
        if integer_valuation(n, p) > numerator:
            failures += 1
        if n in endpoints:
            observed[endpoints[n]] = failures
    for d in range(1, maximum_d + 1):
        expected = sum(a[:d])
        assert observed[d] == expected, (p, d, observed[d], expected)
        records.append({'prime': p, 'd': d, 'strict_endpoint_bound': powers[d],
                        'direct_legendre_count': observed[d],
                        'padded_recurrence_count': expected})

assert next(x['direct_legendre_count'] for x in records if x['prime'] == 2 and x['d'] == 4) == 2
assert next(x['direct_legendre_count'] for x in records if x['prime'] == 3 and x['d'] == 3) == 4
report = {
    'status': 'PASS_independent_exact_finite_audit',
    'reviewer': '/root',
    'definition': 'For0<n<p^d, count v_p(n)>v_p(binomial(2n,n)). Equivalently sum padded unit-word coefficients through cost d-1.',
    'unit_endpoints_not_enumerated': 'They cannot fail at p because v_p(n)=0.',
    'methods': ['Direct integer valuation and Legendre factorial sums',
                'Separate proposed coefficient recurrence, with binary initial conditions'],
    'enumerated_multiples': enumerated_multiples,
    'cube_counts_checked': len(records),
    'records': records,
    'scope': 'Finite validation of the exact stated convention; no universal theorem, window transfer or endpoint existence follows from this audit alone.',
}
path = Path(__file__).with_name('PADDED_CARRY_COUNTS_ROOT_AUDIT.json')
path.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'enumerated_multiples': enumerated_multiples,
                  'cube_counts_checked': len(records),
                  'audit_sha256': hashlib.sha256(path.read_bytes()).hexdigest()}))
