#!/usr/bin/env python3
"""Scoped independent arithmetic for the one prescribed nine-donor family.

Root previously checked a scalar balance, so this is not the sole
independent whole-theorem approval. No author module is imported.
Ramanujan sums use the closed prime-power cases, not a Mobius divisor sum.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json

PACKET = Path(__file__).resolve().parent.parent


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def valuation(n, p):
    a = 0
    while n % p == 0:
        n //= p
        a += 1
    return a


def ramanujan_power(p, a, k):
    if a == 0:
        return 1
    if k % (p ** a) == 0:
        return (p - 1) * p ** (a - 1)
    if k % (p ** (a - 1)) == 0:
        return -p ** (a - 1)
    return 0


def moment(parts, n, squarefree=False):
    result = F(1)
    for p in primes(n):
        height = 1 if squarefree else valuation(n, p) + 1
        numerator = sum((F(prod(ramanujan_power(p, a, k) for k in parts), p ** a)
                         for a in range(height + 1)), F(0))
        result *= numerator / F(p + 1, p)
    return result


def z(parts):
    return prod(k ** m * factorial(m) for k, m in Counter(parts).items())


def main():
    manifest = json.loads((PACKET / 'MANIFEST.json').read_text())
    bindings = []
    for item in manifest['files']:
        raw = (PACKET / item['path']).read_bytes()
        assert len(raw) == item['bytes'] and sha256(raw).hexdigest() == item['sha256']
        bindings.append({k: item[k] for k in ['path', 'sha256']})
    p, q, mu = 7, 13, (1, 1, 2, 3)
    n = p * q
    nu = list(mu)
    nu.remove(1)
    source = tuple(sorted([p*p] + [p*k for k in nu]))
    source_sf_moment = moment(source, n, True)
    source_full_moment = moment(source, n)
    source_sf = source_sf_moment / z(source)
    source_actual = source_full_moment / z(source)
    assert source_sf_moment == F(1303, 96) and source_full_moment == F(-755, 96)
    assert source_sf == F(1303, 9680832) and source_actual == F(-755, 9680832)
    marker = moment(mu, sum(mu)) / z(nu)
    loss = marker / (p + 1) ** 2
    assert marker == F(1, 72) and loss == F(1, 4608)
    expected = [F(-35, 36), F(49, 400), F(-35, 288),
                F(-35, 144), F(49, 400), F(-35, 576),
                F(-35, 216), F(343, 1200), F(-35, 432)]
    rows, seen = [], set()
    for b in sorted(set(nu)):
        for a in range(1, (p + 1) // 2):
            eta = list(nu)
            multiplicity = eta.count(b)
            eta.remove(b)
            donor = tuple(sorted([p*a, p*(p-a), b*a, b*(p-a)] + [p*k for k in eta]))
            assert sum(donor) == n and len(donor) == 6 and gcd(*donor) == 1
            assert donor not in seen
            seen.add(donor)
            nonmultiples = [k for k in donor if k % p]
            assert len(nonmultiples) == 2
            recovered_b = gcd(*nonmultiples)
            recovered_a = min(nonmultiples) // recovered_b
            restored = list(donor)
            for k in [recovered_b*recovered_a, recovered_b*(p-recovered_a),
                      p*recovered_a, p*(p-recovered_a)]:
                restored.remove(k)
            recovered_mu = tuple(sorted([1, recovered_b] + [k // p for k in restored]))
            assert (recovered_mu, recovered_b, recovered_a) == (mu, b, a)
            denominator_ratio = F(p*multiplicity, b*a*a*(p-a)**2*(eta.count(a)+1)*(eta.count(p-a)+1))
            assert F(z(source), z(donor)) == denominator_ratio
            full_moment = moment(donor, n)
            assert full_moment == moment(donor, n, True)
            weight = full_moment / z(donor)
            ratio = weight / source_sf
            assert ratio == expected[len(rows)]
            flips = []
            for ell in primes(n):
                if ell in [2, p]:
                    continue
                j = sum(k % ell == 0 for k in mu)
                divides_split = a*(p-a) % ell == 0
                if (j == 1 and divides_split) or (b % ell == 0 and j >= 2 and not divides_split):
                    flips.append(ell)
            assert (1 if weight > 0 else -1) == (-1)**len(flips)
            rows.append({'b': b, 'a': a, 'donor': list(donor), 'denominator_ratio': str(denominator_ratio),
                         'actual_moment': str(full_moment), 'weight': str(weight), 'ratio': str(ratio),
                         'sign_flip_primes': flips, 'unique_recovery': True})
    positive = [row for row in rows if F(row['weight']) > 0]
    paid = sum((F(row['weight']) for row in positive), F(0))
    assert len(positive) == 3 and all(row['a'] == 2 for row in positive)
    assert paid / source_sf == F(637, 1200)
    actual_maximum, reservoir_maximum = source_actual + paid, source_sf + paid - loss
    assert actual_maximum == F(-75989, 11616998400) < 0
    assert reservoir_maximum == F(-127439, 11616998400) < 0
    assert actual_maximum - reservoir_maximum == loss / p**2 == F(1, 225792)
    print(json.dumps({'verdict': 'PASS_SCOPED_ARITHMETIC', 'source_bindings': bindings,
                      'all_cutoff_primes': primes(n), 'source': list(source),
                      'source_squarefree': str(source_sf), 'source_actual': str(source_actual),
                      'designated_loss': str(loss), 'donors': rows, 'distinct_donors': len(seen),
                      'positive_donors': len(positive), 'maximal_actual_block': str(actual_maximum),
                      'maximal_designated_reservoir': str(reservoir_maximum),
                      'author_module_imported': False, 'full_e91_computed': False,
                      'coefficient_index_scan': False, 'root_prior_scalar_contribution_disclosed': True,
                      'sole_whole_theorem_approval': False}, indent=2))


if __name__ == '__main__':
    main()
