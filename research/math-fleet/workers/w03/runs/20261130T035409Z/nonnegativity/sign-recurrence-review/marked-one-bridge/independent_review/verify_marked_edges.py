#!/usr/bin/env python3
"""Selected exact edge fixtures for the marked-one identity; no range scan."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import factorial, gcd, prod
from pathlib import Path
import json
import sys

COMMON_ANCESTOR = Path(__file__).resolve().parents[3]
EXPECTED_INPUTS = {
    'fixed_excess_certificates.py': 'ec046216ed243c7858937507092efd26b2681f6a716db9bc3cc04d4f5c290666',
    'explore_groups.py': '7aae303d95d216cb859ccdfd8d059f53ac0bc97a5cababbda1dc6d5963d13e15',
    'certificates.py': '61089525de5d9af9f15d65cd1927253ab4522a0e42939999f34ce66faeac5433',
}
# Explicit supported layouts only: canonical publication has common inputs
# directly in run/nonnegativity; scratch has them in nonnegativity-research.
SOURCE_LAYOUTS = [
    ('canonical_run_nonnegativity', COMMON_ANCESTOR),
    ('scratch_nonnegativity_research', COMMON_ANCESTOR/'nonnegativity-research'),
]
MATCHING_LAYOUTS = [(label, base) for label, base in SOURCE_LAYOUTS
                    if all((base/name).is_file() for name in EXPECTED_INPUTS)]
if len(MATCHING_LAYOUTS) != 1:
    raise RuntimeError('Expected exactly one of the two supported source layouts')
INPUT_LAYOUT, INPUT_BASE = MATCHING_LAYOUTS[0]
for name, expected in EXPECTED_INPUTS.items():
    assert sha256((INPUT_BASE/name).read_bytes()).hexdigest() == expected, name
sys.path.insert(0, str(INPUT_BASE))
from fixed_excess_certificates import explicit_excess_coefficients

IMPORTED_INPUTS = {}
for name, expected in EXPECTED_INPUTS.items():
    actual_file = Path(sys.modules[Path(name).stem].__file__).resolve()
    assert actual_file == (INPUT_BASE/name).resolve(), name
    actual_hash = sha256(actual_file.read_bytes()).hexdigest()
    assert actual_hash == expected, name
    IMPORTED_INPUTS[name] = actual_hash


def primes(n):
    return [p for p in range(2, n+1) if all(p%d for d in range(2, p))]


def squarefree_divisors(ps):
    return [(prod(group), (-1)**len(group))
            for k in range(len(ps)+1) for group in combinations(ps, k)]


def mu(n):
    count = 0
    for p in primes(n):
        if n % (p*p) == 0:
            return 0
        if n % p == 0:
            count += 1
    return (-1)**count


def ram(d, k):
    return sum(a*mu(d//a) for a in range(1, gcd(d, k)+1) if gcd(d, k)%a == 0)


def partitions(n, minimum=1):
    if n == 0:
        yield ()
        return
    for first in range(minimum, n+1):
        for tail in partitions(n-first, first):
            yield (first,)+tail


def marked(n, restrict_r=None):
    ps = primes(n)
    ds = squarefree_divisors(ps)
    normalizer = prod(F(p+1, p) for p in ps)
    result = F(0)
    for parts in partitions(n):
        r = len(parts)
        ones = parts.count(1)
        if r%2 or not ones or (restrict_r is not None and r != restrict_r):
            continue
        moment = sum((F(prod(ram(d, k) for k in parts), d*normalizer)
                      for d, _ in ds), F(0))
        z = prod(k**m*factorial(m) for k, m in Counter(parts).items())
        result += ones*moment/z
    return result


def signed_tau(k):
    ps = [p for p in primes(k) if p != 2]
    ds = squarefree_divisors(ps)
    normalizer = prod(F(p+1, p) for p in ps)
    total = F(0)
    for d, mobius_d in ds:
        rows = [[1]+[0]*k, [1]+[0]*k]
        for e in range(1, k+1):
            z = mu(d//e) if d%e == 0 else 0
            for row, sign in zip(rows, [z, -z]):
                if sign == 1:
                    for j in range(k, e-1, -1):
                        row[j] -= row[j-e]
                elif sign == -1:
                    for j in range(e, k+1):
                        row[j] += row[j-e]
        total += F(mobius_d*(rows[0][k]-rows[1][k]), 2*d*normalizer)
    return total


def falling(x, s):
    return prod(x-j for j in range(s))


def main():
    global_rows = []
    for n in [2, 3, 10]:
        W = marked(n)
        tau = signed_tau(n-1)
        alpha = F(2+(-1)**n, 3)
        assert W == -alpha*tau
        global_rows.append({'n': n, 'W': str(W), 'tau': str(tau),
                            'alpha': str(alpha)})
    shifted_rows = []
    for r, delta in [(2, 0), (4, 0), (2, 6), (4, 6), (6, 6), (4, 7)]:
        B = {0: F(1)} if delta == 0 else explicit_excess_coefficients(delta)[0]
        shifted = sum((b*falling(r-1, s) for s, b in B.items()), F(0))/factorial(r-1)
        actual = marked(r+delta, r)
        assert actual == shifted
        shifted_rows.append({'r': r, 'delta': delta, 'W': str(actual),
                             'shifted_polynomial_value_over_factorial': str(shifted)})
    assert signed_tau(1) == -1
    assert marked(2) == 1
    assert F(3, 8)-marked(2)/4 == F(1, 8)
    result = {'status': 'PASS_TARGETED_MARKED_EDGES', 'global_fixtures': global_rows,
        'shift_fixtures': shifted_rows, 'quarter_defect_m2': '1/8',
        'resolved_input_layout': INPUT_LAYOUT, 'actual_imported_input_sha256': IMPORTED_INPUTS,
        'script_sha256': sha256(Path(__file__).read_bytes()).hexdigest(),
        'range_scan_performed': False, 'kernel_checked': False,
        'scope': 'Exact selected edge checks; universal proof is reviewed separately.'}
    out = Path(__file__).with_name('MARKED_EDGE_RESULT.json')
    out.write_text(json.dumps(result, indent=2, sort_keys=True)+'\n')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
