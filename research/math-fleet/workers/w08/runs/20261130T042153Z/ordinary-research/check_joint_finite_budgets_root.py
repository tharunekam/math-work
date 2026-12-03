"""Independently verify finite carry budgets using characteristic polynomials.

This does not import the author's digit-state implementation.  For odd p=2h+1,
the full-cube carry polynomial P_d(y) satisfies Cayley-Hamilton:
P_d=(h+1)(1+y)P_{d-1}-p*y*P_{d-2}, with P_0=1,
P_1=(h+1)+h*y.  The binary polynomial is (1+y)^d.
The padded-unit cumulative count is obtained from its separate order-two
generating-function recurrence. All assertions use integers.
"""
from pathlib import Path
from math import comb
import hashlib
import json

HERE = Path(__file__).resolve().parent
AUTHOR = HERE / 'JOINT_CARRY_VALUATION_AUDIT.json'
EXPECTED_AUTHOR_SHA = 'a323cdb2296a3c392c4f7ffb6d9a2796575b1b3d5788850e2c62138a616d1e02'


def low_carry_cube(p, d, threshold):
    if threshold <= 0:
        return 0
    if p == 2:
        return sum(comb(d, k) for k in range(min(d + 1, threshold)))
    h = (p - 1) // 2
    old = [1] + [0] * (threshold - 1)
    if d == 0:
        return 1
    current = [h + 1] + ([h] if threshold >= 2 else [])
    current += [0] * (threshold - len(current))
    for _ in range(2, d + 1):
        nxt = [(h + 1) * current[k]
               + ((h + 1) * current[k - 1] - p * old[k - 1] if k else 0)
               for k in range(threshold)]
        assert all(v >= 0 for v in nxt)
        old, current = current, nxt
    return sum(current)


def padded_cumulative(p, limit):
    if limit < 0:
        return 0
    if p == 2:
        values = [0, 0, 1]
        a, b = 1, 1
    else:
        h = (p - 1) // 2
        values = [0, h, h * (h + 2)]
        a, b = h, p
    for _ in range(3, limit + 1):
        values.append(a * values[-1] + b * values[-2])
    return sum(values[:limit + 1])


def factorial_cost(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def minimal_cube(p, bound):
    d, power = 0, 1
    while power <= bound:
        d, power = d + 1, power * p
    return d, power


def calculate_record(width, height):
    records = []
    primes = [p for p in range(2, width)
              if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    for p in primes:
        d, cube = minimal_cube(p, height)
        e0, _ = minimal_cube(p, width - 1)
        kappa = factorial_cost(width - 1, p)
        r = kappa + e0 - 1
        a = low_carry_cube(p, d, r)
        limit = d + kappa - 1
        s = padded_cumulative(p, limit)
        records.append(dict(prime=p, cube_digits=d, cube_upper_exclusive=cube,
                            factorial_cost=kappa, exact_valuation_cutoff=e0,
                            small_valuation_carry_threshold=r,
                            low_carry_cube_count=a, padded_word_cost_limit=limit,
                            padded_word_cumulative_count=s,
                            local_uncapped_bound=a + width * s))
    total = sum(r['local_uncapped_bound'] for r in records)
    return dict(width=width, height=height, interval_size=height - width + 1,
                exception_bound=min(height - width + 1, total),
                uncapped_sum=total, local_records=records)


def main():
    raw = AUTHOR.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_AUTHOR_SHA
    author = json.loads(raw)
    verified = []
    for record in author['finite_height_certificates']:
        expected = calculate_record(record['width'], record['height'])
        assert all(record[k] == v for k, v in expected.items())
        verified.append(expected)
    report = dict(
        status='independent_integer_recurrence_verification_passed',
        reviewer='/root',
        script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        author_audit_sha256=EXPECTED_AUTHOR_SHA,
        method='Cayley-Hamilton polynomial recurrence, binary binomial sum, and padded-unit recurrence; no author code imported',
        verified_heights=len(verified),
        verified_prime_height_records=sum(len(r['local_records']) for r in verified),
        certificates=verified,
        scope='Integer failure upper budgets only; no governor count, Lean verdict, or endpoint-existence claim.')
    output = HERE / 'JOINT_FINITE_BUDGETS_ROOT_REVIEW.json'
    output.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k != 'certificates'}, indent=2))
    print(json.dumps([dict(height=r['height'], exception_bound=r['exception_bound']) for r in verified]))


if __name__ == '__main__':
    main()
