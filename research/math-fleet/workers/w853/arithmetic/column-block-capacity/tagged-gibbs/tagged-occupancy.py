"""Exact band cofactors and true Gibbs weights for a path with finitely many changed bands."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess

BINARY = Path(__file__).with_name('tagged')


def interpolate(values):
    """Recover monomial coefficients from consecutive evaluations by Newton differences."""
    out = [Fraction(0) for _ in values]
    basis = [Fraction(1)]
    row = list(values)
    for k in range(len(values)):
        for j, value in enumerate(basis):
            out[j] += row[0] * value
        row = [b-a for a, b in zip(row, row[1:])]
        new_basis = [Fraction(0)] * (len(basis)+1)
        for j, value in enumerate(basis):
            new_basis[j] -= k * value / (k+1)
            new_basis[j+1] += value / (k+1)
        basis = new_basis
    if any(c.denominator != 1 or c < 0 for c in out):
        raise ArithmeticError('tagged coefficient is not a nonnegative integer')
    return [int(c) for c in out]


def transfer(n, inner, block=None):
    if not 2 <= n <= 110 or len(inner) >= n or any(type(w) is not int or not 1 <= w <= 32767 for w in inner):
        raise ValueError('positive integer weights in 1..32767, fewer than n entries required')
    if any(w != i for i, w in enumerate(inner[6:], 7)):
        raise ValueError('changed weights must lie in bands 1..6')
    if block is None:
        block = n if n <= 24 else min(n, 8)
    if not 2 <= block <= n:
        raise ValueError('block must lie in [2,n]')
    weights = [0] + list(inner) + list(range(len(inner)+1,n))
    grid, per = [], None
    for t in range((n-1)//block+1):
        raw = subprocess.check_output([BINARY, str(n), ','.join(map(str,inner)), str(block), str(t)], text=True)
        p, digits = raw.splitlines()
        p, digits = int(p), list(map(int,digits.split()))
        if len(digits) != block or per is not None and p != per:
            raise ArithmeticError('inconsistent tag evaluation')
        per = p
        grid.append(digits)
    coeffs = [0]*n
    for r, values in enumerate(zip(*grid)):
        for j, c in enumerate(interpolate(values)):
            if r+j*block < n:
                coeffs[r+j*block] = c
            elif c:
                raise ArithmeticError('tag degree above n-1')
    numerators = [2*w*c for w,c in zip(weights,coeffs)]
    if per <= 0 or sum(numerators) != n*per:
        raise ArithmeticError('weighted sum of cofactors must equal n times the permanent')
    return {'order': n, 'weightByDistance': weights, 'permanent': str(per),
            'upperCofactorByDistance': list(map(str,coeffs)),
            'occupancyNumerator': list(map(str,numerators)), 'occupancyDenominator': str(per)}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('order', type=int)
    parser.add_argument('inner', help="comma-separated weights starting at distance one, or '-' for the natural path")
    parser.add_argument('--block', type=int)
    args = parser.parse_args()
    inner = [] if args.inner == '-' else list(map(int,args.inner.split(',')))
    print(json.dumps(transfer(args.order, inner, args.block), indent=2))
