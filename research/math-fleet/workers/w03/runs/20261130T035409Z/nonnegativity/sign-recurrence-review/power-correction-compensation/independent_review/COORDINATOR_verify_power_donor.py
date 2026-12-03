#!/usr/bin/env python3
"""Independent noncontributor verification of one fixed auxiliary constant
and four prescribed partition moments. No author module is imported.

K is reconstructed by a smallest-prime-factor recurrence. The moment check
uses the closed prime-power Ramanujan formula over every prime through77,
instead of the author's finite divisor sums over a reduced modulus.
"""
from pathlib import Path
from fractions import Fraction
from collections import Counter
from math import gcd, prod, factorial
import hashlib
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
SOURCE_SHA = 'b25046c9f5cc506765c4e009b90643274f5810bfd029a88858b49b11655c8a9c'
MANIFEST_SHA = '432fd309e2107c64cea70c4ca5823c50fa37ff6ac6a313910173bb9a83da1007'
RESULT_SHA = '43d5c0370412ef8a0bbd4d75109319036052aff29545fd91f54a6386ac9b06a7'
A = 1024
GRID = 1000000


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked(path, expected):
    data = path.read_bytes()
    assert sha(data) == expected
    return data


def sieve(limit):
    spf = list(range(limit + 1))
    for p in range(2, limit + 1):
        if spf[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if spf[multiple] == multiple:
                    spf[multiple] = p
    return spf


def verify_constant(expected):
    spf = sieve(A)
    values = [Fraction(0)] * (A + 1)
    values[1] = Fraction(1)
    for n in range(2, A + 1):
        p = spf[n]
        m = n // p
        if p == 2 or m % p == 0:
            values[n] = values[m]
        else:
            values[n] = values[m] * Fraction(p * p - p + 1, p + 1)
        assert values[n] >= 1
    floors = []
    exact = Fraction(1, 8)
    for n in range(3, A + 1):
        term = values[n] / (n * n)
        assert term > 0
        exact += term
        quotient, remainder = divmod(GRID * term.numerator, term.denominator)
        assert 0 <= remainder < term.denominator
        assert Fraction(quotient, GRID) <= term
        floors.append((n, quotient))
    floor_sum = sum(value for _, value in floors)
    lower = Fraction(1, 8) + Fraction(floor_sum, GRID)
    assert len(floors) == 1022
    assert floor_sum == 2648519 == expected['floor_sum_integer']
    assert lower == Fraction(2773519, 1000000) == Fraction(expected['rigorous_lower_bound'])
    assert exact >= lower > 2
    assert sha(str(exact).encode()) == expected['exact_T_sha256']
    blocks = []
    for end in range(64, A + 1, 64):
        start = max(3, end - 63)
        blocks.append({'start': start, 'end': end,
                       'integer_floor_sum': sum(value for n, value in floors if start <= n <= end)})
    assert sum(b['integer_floor_sum'] for b in blocks) == floor_sum
    return {'method': 'Smallest-prime-factor recurrence; exact integer quotients; no author imports',
            'A': A, 'grid': GRID, 'positive_terms': len(floors),
            'floor_sum': floor_sum, 'lower_bound': str(lower),
            'strict_margin_above_two': str(lower - 2),
            'exact_T_sha256': sha(str(exact).encode()),
            'floor_records_sha256': sha(json.dumps(floors, separators=(',', ':')).encode()),
            'floor_block_sums': blocks}


def prime_power_ramanujan(p, power, part):
    if power == 0:
        return 1
    if part % (p ** power) == 0:
        return p ** (power - 1) * (p - 1)
    if part % (p ** (power - 1)) == 0:
        return -(p ** (power - 1))
    return 0


def partition_weight(parts, primes, squarefree=False):
    degree = sum(parts)
    moment = Fraction(1)
    local = []
    for p in primes:
        exponent = 1
        remaining = degree
        if not squarefree:
            while remaining % p == 0:
                remaining //= p
                exponent += 1
        numerator = sum((Fraction(prod(prime_power_ramanujan(p, power, part)
                                       for part in parts), p ** power)
                         for power in range(exponent + 1)), start=Fraction())
        factor = numerator / Fraction(p + 1, p)
        moment *= factor
        if factor != 1:
            local.append({'prime': p, 'exponent': exponent, 'moment_factor': str(factor)})
    denominator = prod(part ** multiplicity * factorial(multiplicity)
                       for part, multiplicity in Counter(parts).items())
    return moment / denominator, local, denominator


def verify_four_moments(expected):
    spf = sieve(77)
    primes = [p for p in range(2, 78) if spf[p] == p]
    assert primes == [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
    source = (7, 7, 14, 49)
    donors = [(1,6,7,7,14,42), (2,5,7,14,14,35), (3,4,7,14,21,28)]
    assert source == tuple(expected['source_partition'])
    sf, sf_local, source_z = partition_weight(source, primes, True)
    full, full_local, _ = partition_weight(source, primes)
    assert sf == Fraction(1303,1613472) == Fraction(expected['squarefree_source_weight'])
    assert full == -Fraction(755,1613472) == Fraction(expected['actual_source_weight'])
    assert full - sf == -Fraction(1,784)
    rows = []
    all_seen = {source}
    for parts, known in zip(donors, expected['donors'], strict=True):
        assert sum(parts) == 77 and len(parts) == 6 and gcd(*parts) == 1
        assert parts == tuple(known['partition']) and parts not in all_seen
        assert 49 not in parts
        all_seen.add(parts)
        weight, local, denominator = partition_weight(parts, primes)
        sf_weight, _, _ = partition_weight(parts, primes, True)
        assert weight == sf_weight > 0
        assert weight == Fraction(known['actual_and_squarefree_weight'])
        assert weight / sf == Fraction(known['ratio_to_squarefree_source'])
        rows.append({'parts': list(parts), 'cycle_denominator': denominator,
                     'actual_weight': str(weight), 'ratio_to_squarefree_source': str(weight / sf),
                     'nontrivial_full_local_factors': local})
    total_donors = sum((Fraction(row['actual_weight']) for row in rows), start=Fraction())
    assert total_donors / sf == Fraction(1813,2400)
    loss = Fraction(1, 12) / (8 ** 2)
    assert loss == Fraction(expected['explicit_marked_loss_W_over_pplus1_squared'])
    reservoir_margin = sf + total_donors - loss
    actual_block = full + total_donors
    assert reservoir_margin == Fraction(447439,3872332800) > 0
    assert actual_block == Fraction(550339,3872332800) > 0
    assert actual_block - reservoir_margin == loss / 49
    return {'method': 'Local prime-power Ramanujan formula at the full degree77 cutoff',
            'complete_prime_list': primes, 'prime_count': len(primes),
            'full_modulus': str(77 * prod(primes)),
            'partition_count': 4, 'source': {'parts': list(source),
            'cycle_denominator': source_z, 'squarefree_weight': str(sf), 'actual_weight': str(full),
            'squarefree_nontrivial_factors': sf_local, 'actual_nontrivial_factors': full_local},
            'donors': rows, 'designated_loss': str(loss),
            'squarefree_source_reservoir_margin': str(reservoir_margin),
            'actual_block': str(actual_block)}


def main():
    checked(PACKET / 'POWER_CORRECTION_DONOR_BLOCK.md', SOURCE_SHA)
    manifest = json.loads(checked(PACKET / 'MANIFEST.json', MANIFEST_SHA))
    for row in manifest['files']:
        data = checked(PACKET / row['path'], row['sha256'])
        assert len(data) == row['bytes']
        assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest() == row['git_blob_sha1']
    author = json.loads(checked(PACKET / 'POWER_DONOR_RESULT.json', RESULT_SHA))
    assert author['status'] == 'PASS'
    constant = verify_constant(author['auxiliary_constant'])
    moments = verify_four_moments(author['actual_predeclared_partition_block'])
    result = {'verdict': 'PASS', 'reviewer': '/root/coordinator_adapter',
              'source_sha256': SOURCE_SHA, 'manifest_sha256': MANIFEST_SHA,
              'author_result_sha256': RESULT_SHA, 'checker_sha256': sha(Path(__file__).read_bytes()),
              'independent_positive_constant': constant, 'independent_full_cutoff_moments': moments,
              'author_modules_imported': False, 'coefficient_range_scan': False,
              'whole_catalogue_coefficient_computed': False, 'lean_invocation': False}
    output = HERE / 'COORDINATOR_POWER_DONOR_REPLAY.json'
    with output.open('x') as file:
        json.dump(result, file, indent=2, sort_keys=True)
        file.write('\n')
    print(json.dumps({'verdict': 'PASS', 'T_lower': constant['lower_bound'],
                      'four_partition_block': moments['actual_block'],
                      'result_sha256': sha(output.read_bytes()),
                      'checker_sha256': result['checker_sha256']}))


if __name__ == '__main__':
    main()
