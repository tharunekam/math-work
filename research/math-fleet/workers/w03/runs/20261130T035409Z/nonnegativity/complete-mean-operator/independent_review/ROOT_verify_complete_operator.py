#!/usr/bin/env python3
"""Independent literal-product replay of the frozen completed-kernel packet.

Only the declared degree-four class values, finite odd-kernel matrices,
and the already prescribed entry (4,102) are evaluated. No author module
is imported. The stress calculation uses five core primes instead of four,
and algebraic square-root/reciprocal recurrences instead of exponential
recurrences. All 27 cutoff primes remain in the probability denominator.
"""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from math import factorial, gcd, isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
WORKSPACE = PACKET.parents[1]


def primes(n):
    return [p for p in range(2, n + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def mobius(n):
    result = 1
    for p in primes(isqrt(n)):
        if n % p == 0:
            n //= p
            result = -result
            if n % p == 0:
                return 0
    return -result if n > 1 else result


def ramanujan(d, k):
    return sum(a * mobius(d // a) for a in divisors(gcd(d, k)))


def degree_four_moment(parts, modulus):
    return sum((F(prod(ramanujan(d, k) for k in parts), d)
                for d in divisors(modulus)), F(0)) / 2


def z(parts):
    return prod(k ** m * factorial(m) for k, m in Counter(parts).items())


def literal_r(selected, degree):
    factors = [(1, 1)]
    for p in selected:
        factors += [(d * p, -sign) for d, sign in list(factors)]
    out = [1] + [0] * degree
    for d, sign in factors:
        if d > degree:
            continue
        if sign == 1:
            for j in range(degree, d - 1, -1):
                out[j] -= out[j - d]
        else:
            for j in range(d, degree + 1):
                out[j] += out[j - d]
    return out


def half_series(selected, degree):
    ordinary = literal_r(selected, degree)
    scaled = [c * 4 ** j for j, c in enumerate(ordinary)]
    square_root = [1] + [0] * degree
    for j in range(1, degree + 1):
        numerator = scaled[j] - sum(square_root[i] * square_root[j-i]
                                    for i in range(1, j))
        assert numerator % 2 == 0
        square_root[j] = numerator // 2
    reciprocal = [1] + [0] * degree
    for j in range(1, degree + 1):
        reciprocal[j] = -sum(square_root[i] * reciprocal[j-i]
                             for i in range(1, j + 1))
    return square_root, reciprocal


def multiply_large_factor(poly, substituted_half, p, degree):
    result = [(p + 1) * c for c in poly]
    for k in range(1, degree // p + 1):
        coefficient = substituted_half[k] * 4 ** ((p - 1) * k)
        for j in range(p * k, degree + 1):
            result[j] += coefficient * poly[j - p * k]
    return result


def stress_entry():
    cutoff, degree = 106, 102
    all_primes = primes(cutoff)
    small = [2, 3, 5, 7, 11]
    large = [p for p in all_primes if p not in small]
    assert large[0] * large[1] > cutoff
    denominator = prod(p + 1 for p in all_primes)
    numerator_one = numerator_two = 0
    for mask in range(1 << len(small)):
        selected = [p for i, p in enumerate(small) if mask & (1 << i)]
        weight = prod(p for p in small if p not in selected)
        root, inverse = half_series(selected, degree)
        short_four = root[4] - inverse[4]
        short_two = root[2] - inverse[2]
        averaged_root, averaged_inverse = root[:], inverse[:]
        for p in large:
            averaged_root = multiply_large_factor(averaged_root, inverse, p, degree)
            averaged_inverse = multiply_large_factor(averaged_inverse, root, p, degree)
        numerator_one += weight * short_four * (averaged_root[102] - averaged_inverse[102])
        if 2 in selected:
            numerator_two += weight * short_two * (averaged_root[51] - averaged_inverse[51])
    squarefree = F(numerator_one, denominator * 4 ** 106)
    correction = F(numerator_two, 2 * denominator * 4 ** 53)
    frozen = json.loads((PACKET / 'HALF_POWER_STRESS_RESULT.json').read_text())
    assert squarefree == F(frozen['squarefree_gram_entry']) > 0
    assert correction == F(frozen['dilation_two_gram_contribution']) < 0
    assert squarefree + correction == F(frozen['actual_full_power_gram_entry']) > 0
    return {'pair': [4, 102], 'cutoff': cutoff, 'all_primes': all_primes,
            'small_core_primes': small, 'small_core_count': 32,
            'squarefree': str(squarefree), 'correction': str(correction),
            'complete': str(squarefree + correction),
            'algorithm': 'literal integer Euler products, algebraic square root, and reciprocal at 4x'}


def main():
    binding_hashes = {
        'FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md': '312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e',
        'MANIFEST.json': 'f8ff2ac37d3be16beed2d4e098538cf95f0ec58f4195cdaadd224a959c616951',
        'schur-family-addendum/ALL_INDEX_SCHUR_OBSTRUCTION.md': 'bc77b534b2d321ae9fdc330f3ab459600c9efe7b632b2ccf0175399c7f6ff09f',
        'schur-family-addendum/MANIFEST.json': '1743fb8aa7272ffb7bafe527e2a701e97ae88bbbd0715b088ed61a3f4f2720ea'}
    for name, expected in binding_hashes.items():
        assert sha256((PACKET / name).read_bytes()).hexdigest() == expected
    manifest = json.loads((PACKET / 'MANIFEST.json').read_text())
    bindings = []
    for item in manifest['files'] + manifest['input_bindings']:
        path = PACKET / item['path'] if 'path' in item else WORKSPACE / item['workspace_relative_path']
        raw = path.read_bytes()
        assert len(raw) == item['bytes'] and sha256(raw).hexdigest() == item['sha256']
        bindings.append({'path': str(path.relative_to(WORKSPACE)), 'sha256': item['sha256']})
    types = [(1, 1, 1, 1), (2, 2), (3, 1)]
    sf = [degree_four_moment(t, 6) for t in types]
    full = [degree_four_moment(t, 24) for t in types]
    assert sf == [F(1), F(1), F(1, 4)]
    assert full == [F(1), F(5, 3), F(1, 4)]
    characters = {'4': [1, 1, 1], '31': [3, -1, 0], '22': [2, 2, -1],
                  '211': [3, -1, 0], '1111': [1, 1, 1]}
    schur_sf = {k: sum((v * m / z(t) for v, m, t in zip(row, sf, types)), F(0))
                for k, row in characters.items()}
    schur_full = {k: sum((v * m / z(t) for v, m, t in zip(row, full, types)), F(0))
                  for k, row in characters.items()}
    assert list(schur_sf.values()) == [F(1, 4), F(0), F(1, 4), F(0), F(1, 4)]
    assert list(schur_full.values()) == [F(1, 3), F(-1, 12), F(5, 12), F(-1, 12), F(1, 3)]
    for selected in [[], [3]]:
        root, inverse = half_series(selected, 4)
        assert [F(root[k] - inverse[k], 4 ** k) for k in [1, 2, 4]] == [F(-1), F(-1, 2), F(-5, 16)]
    original = [[F(1), F(1, 2)], [F(1, 2), F(1, 4)]]
    doubled = [[F(1, 4), F(5, 32)], [F(5, 32), F(25, 256)]]
    vector = [5, -8]
    energy = lambda matrix: sum(vector[i] * vector[j] * matrix[i][j] for i in range(2) for j in range(2))
    assert energy(original) == 1 and energy(doubled) == 0
    difference = [[doubled[i][j] - original[i][j] / 4 for j in range(2)] for i in range(2)]
    determinant = difference[0][0] * difference[1][1] - difference[0][1] * difference[1][0]
    assert determinant == F(-1, 1024)
    result = {'verdict': 'PASS', 'repository': 'tharunekam/open-math-agents',
              'frozen_hashes': binding_hashes, 'input_bindings': bindings,
              'degree_four': {'actual_modulus': 24, 'squarefree_modulus': 6,
                             'squarefree_moments': list(map(str, sf)), 'actual_moments': list(map(str, full)),
                             'squarefree_schur': {k: str(v) for k, v in schur_sf.items()},
                             'actual_schur': {k: str(v) for k, v in schur_full.items()}},
              'loewner': {'vector': vector, 'original_energy': str(energy(original)),
                         'doubled_energy': str(energy(doubled)), 'quarter_determinant': str(determinant)},
              'stress': stress_entry(), 'author_module_imported': False,
              'coefficient_range_scan': False, 'full_coefficient_computed': False,
              'all_index_proof_from_computation': False, 'lean_claim': False}
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
