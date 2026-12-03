#!/usr/bin/env python3
"""One targeted exact obstruction to allocation within part sizes 1,2,3.

No range scan: r=102, n=203 is evaluated by a multinomial formula, independent
integer polynomial multiplication, and the direct d=1,2,3,6 Ramanujan moment.
The infinite-family assertion is proved analytically in the report.
"""
from fractions import Fraction as F
from hashlib import sha256
from math import comb, factorial, gcd
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def offcentral_multinomial(r, v):
    delta = r-1
    return sum(comb(r, c)*comb(r-c, delta-2*c)*v**c*3**(delta-2*c)
               for c in range(delta//2+1))


def offcentral_product(r, v):
    # Independent ordinary coefficient multiplication, truncated to r-1.
    coefficients = [1]+[0]*(r-1)
    for _ in range(r):
        next_coefficients = [0]*r
        for k, value in enumerate(coefficients):
            next_coefficients[k] += value
            if k+1 < r:
                next_coefficients[k+1] += 3*value
            if k+2 < r:
                next_coefficients[k+2] += v*value
        coefficients = next_coefficients
    return coefficients[-1]


def ramanujan(d, k):
    # Only squarefree d=1,2,3,6 occur in the targeted direct local check.
    mu = {1: 1, 2: -1, 3: -1, 6: 1}
    return sum(e*mu[d//e] for e in range(1, gcd(d, k)+1)
               if gcd(d, k) % e == 0)


def direct_partition_block(r):
    delta = r-1
    rows = []
    total = F(0)
    for c in range(delta//2+1):
        b = delta-2*c
        a = r-b-c
        assert a >= 1 and b >= 1 and a+b+c == r
        assert a+2*b+3*c == 2*r-1
        moment = sum((F(ramanujan(d, 1)**a * ramanujan(d, 2)**b *
                        ramanujan(d, 3)**c, 2*d) for d in [1, 2, 3, 6]), F(0))
        assert moment == F(3+(-2)**c, 12)
        denominator = factorial(a)*2**b*factorial(b)*3**c*factorial(c)
        contribution = moment/denominator
        total += contribution
        rows.append({'ones': a, 'twos': b, 'threes': c,
                     'moment': str(moment), 'contribution': str(contribution)})
    return total, rows


def main():
    r = 102
    plus = offcentral_multinomial(r, 12)
    minus = offcentral_multinomial(r, -24)
    assert plus == offcentral_product(r, 12)
    assert minus == offcentral_product(r, -24)
    numerator = 3*plus+minus
    expected = -142246299168397064346930661155020530906352742932940788303163825814434943163133236338223711141938873992
    assert numerator == expected < 0
    block = F(numerator, 12*factorial(r)*6**(r-1))
    direct, rows = direct_partition_block(r)
    assert block == direct < 0
    # Exact algebra governing the radius comparison:
    # 105-(3+4sqrt(3))^2 = 24*(2-sqrt(3)) >0, since4>3.
    assert 105-(9+48) == 48 and 2*3*4 == 24 and 4 > 3
    result = {
        'status': 'PASS_TARGETED_EXACT_OBSTRUCTION',
        'repository_scope': 'tharunekam/open-math-agents',
        'r': r, 'delta': r-1, 'n': 2*r-1,
        'ones_present_region': r > r-1,
        'partition_shapes': len(rows),
        'positive_integer_polynomial_coefficient': str(plus),
        'signed_integer_polynomial_coefficient': str(minus),
        'combined_integer_numerator': str(numerator),
        'denominator_formula': '12 * 102! * 6^101',
        'restricted_component_exact': str(block),
        'three_arithmetic_methods_agree': True,
        'rows': rows,
        'script_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'range_scan_performed': False,
        'infinite_family_source': 'THREE_SIZE_BLOCK_OBSTRUCTION.md, generating-function proof',
        'full_cycle_component_computed': False,
        'full_catalog_coefficient_computed': False,
        'kernel_checked': False,
        'independent_peer_review_claimed': False,
    }
    (HERE/'TARGETED_BLOCK_CERTIFICATE.json').write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps({'status': result['status'], 'r': r, 'n': 2*r-1,
                      'partition_shapes': len(rows), 'negative': True,
                      'three_methods_agree': True, 'range_scan_performed': False}))


if __name__ == '__main__':
    main()
