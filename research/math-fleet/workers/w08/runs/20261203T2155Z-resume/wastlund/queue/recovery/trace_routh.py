"""Exact checks of two sufficient conditions for the matching zero-free disk."""
from fractions import Fraction
from functools import reduce
from hashlib import sha256
from math import comb, gcd, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from wastlund41 import disk_polynomial, schur


def primitive(row):
    den = lcm(*(x.denominator for x in row))
    integers = [int(den*x) for x in row]
    scale = reduce(gcd, integers, 0)
    if not scale:
        raise ArithmeticError("zero Routh row needs a separate boundary test")
    return [x//scale for x in integers]


def shifted_numerator(coefficients):
    """Ascending coefficients of P(1-s)."""
    d = len(coefficients) - 1
    return [(-1)**i * sum(comb(j, i)*coefficients[j] for j in range(i, d+1))
            for i in range(d+1)]


def routh_signs(coefficients):
    """Sign-preserving positive rescaling of every Routh row."""
    a = coefficients[::-1]
    rows = [primitive(a[::2]), primitive(a[1::2])]
    while len(rows) < len(a):
        upper, lower = rows[-2:]
        pivot = lower[0]
        assert pivot
        width = max(len(upper), len(lower))
        upper = upper + [0]*(width-len(upper))
        lower = lower + [0]*(width-len(lower))
        next_row = [(1 if pivot > 0 else -1) *
                    (pivot*upper[j] - upper[0]*lower[j]) for j in range(1, width)]
        rows.append(primitive(next_row))
    assert all(row[0] for row in rows)
    return ''.join('+' if row[0] > 0 else '-' for row in rows)


def power_sums(coefficients, length):
    """Newton sums for P(u)=prod(1-u lambda), via -uP'/P."""
    d = len(coefficients)-1
    assert coefficients[0] == 1
    values = [Fraction(0)]
    for j in range(1, length+1):
        s = -j*coefficients[j] if j <= d else 0
        s -= sum(coefficients[i]*values[j-i] for i in range(1, min(j-1, d)+1))
        values.append(s)
    return values[1:]


def main():
    coefficients = disk_polynomial(9, 9, 9)
    exact = ','.join(map(str, coefficients)).encode('ascii')
    print('k=m=n=9 normalized P degree', len(coefficients)-1)
    print('SHA256 of comma-separated exact coefficients', sha256(exact).hexdigest())
    signs = routh_signs(shifted_numerator(coefficients))
    count = sum(left != right for left, right in zip(signs, signs[1:]))
    print('Routh first column for P(1-s) in descending degree:', signs)
    print('zeros in Re(s)>0 counted with multiplicity:', count)
    assert count == 2
    ok, margins = schur(coefficients)
    print('strict closed-disk Schur-Cohn descent:', ok, len(margins), 'steps')
    assert ok
    for k, m, n in [(2,2,2),(3,3,3),(4,4,4),(4,7,11),(5,5,5),(5,8,13),
                    (6,6,6),(7,7,7),(8,8,8),(9,9,9)]:
        p = coefficients if (k,m,n) == (9,9,9) else disk_polynomial(k,m,n)
        tr = power_sums(p, 120)
        print('trace positive, p=1..120, k,m,n=', (k,m,n), all(x>0 for x in tr))


if __name__ == '__main__':
    main()
