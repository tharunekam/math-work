"""Independent homogeneous polynomial evaluation of the three-level receipts."""

from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from math import comb, factorial
from pathlib import Path
import json
import re


def subset_rows(n):
    """Elementary symmetric sums recording the two distinct lower labels."""
    rows = [Counter() for _ in range(n + 1)]
    rows[0][(0, 0)] = 1
    for i in range(n):
        for h in range(i, -1, -1):
            for (a, b), weight in rows[h].items():
                rows[h + 1][(a + (i == 0), b + (i == 1))] += weight
    return rows


def translate(coeffs):
    """Horner evaluation of a polynomial at 1+x, in ascending coefficient order."""
    result = []
    for coeff in reversed(coeffs):
        new = [0] * (len(result) + 1)
        for j, value in enumerate(result):
            new[j] += value
            new[j + 1] += value
        new[0] += coeff
        result = new
    return result


def shifted_rhs(n):
    r = 2 * n - 2
    rows = subset_rows(n)
    denominator = factorial(n)
    raw = Counter()
    for s in range(n + 1):
        effective_s = s if s < n else 0
        q, b = divmod(r - 2 * effective_s, n)
        scale = denominator // sum(rows[b].values())
        for (left, lcount), (right, rcount) in product(rows[effective_s].items(), rows[b].items()):
            key = tuple(q + 2 * i + j for i, j in zip(left, right))
            raw[key] += lcount * rcount * scale
    assert sum(raw.values()) == (2**n) * denominator

    # First replace the upper value C by B+z, one homogeneous slice at a time.
    by_a = defaultdict(lambda: [0] * (r + 1))
    for (a, b), value in raw.items():
        by_a[a][r - a - b] += value
    by_z = defaultdict(lambda: [0] * (r + 1))
    for a, coeffs in by_a.items():
        for z, value in enumerate(translate(coeffs)):
            if value:
                by_z[z][r - a - z] += value
    # Then B=A+y; repeated multiplication constructs both binomial transforms.
    return [translate(by_z[z])[:r - z + 1] for z in range(r + 1)], len(raw)


def iid(n):
    r = 2 * n - 2
    terms = {(0, 0): 1}
    for _ in range(r):
        new = Counter()
        for (y, z), value in terms.items():
            new[y, z] += n * value
            new[y + 1, z] += (n - 1) * value
            new[y, z + 1] += (n - 2) * value
        terms = new
    return terms


def check_case(expected):
    n = expected['n']
    r = 2 * n - 2
    rhs, count = shifted_rhs(n)
    assert count == expected['monomial_count']
    lhs = iid(n)
    denominator = factorial(n)
    scale = denominator // expected['normalization']
    coeffs = []
    for z in range(r + 1):
        for y in range(r - z + 1):
            diff = 2**n * denominator * lhs[y, z] - n**r * rhs[z][y]
            value, rem = divmod(diff, scale)
            assert rem == 0 and value >= 0
            coeffs.append(value)
    assert expected['coefficient_count'] == len(coeffs)
    digest = sha256(json.dumps(coeffs, separators=(',', ':')).encode()).hexdigest()
    assert digest == expected['coefficient_sha256']
    assert expected['zeros'] == coeffs.count(0)
    return len(coeffs)


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[2]
    receipt_path = root / 'root' / 'finite_top' / 'three-level-receipt.json'
    receipt = json.loads(receipt_path.read_text())
    rows = receipt['rows']
    assert [row['n'] for row in rows] == list(range(4, 40))
    total = sum(check_case(row) for row in rows)
    assert total == receipt['coefficient_count'] == 40278
    certified = (root / 'root-lean' / 'CertifiedChoose.lean').read_text()
    data = certified.split('private def table : Array ℕ := #[', 1)[1].split(']', 1)[0]
    table = [int(x) for x in re.findall(r'\d+', data)]
    assert table == [factorial(i) for i in range(len(table))]
    assert len(table) >= 77
    print(json.dumps(dict(dimensions=[4, 39], coefficient_count=total,
        factorial_cache_entries=len(table), receipt_sha256=sha256(receipt_path.read_bytes()).hexdigest())))
