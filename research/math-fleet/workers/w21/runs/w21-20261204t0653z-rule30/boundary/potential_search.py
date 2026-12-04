#!/usr/bin/env python3
"""Finite tests of one specified Lyapunov class; no assertion about Q01.

X has bit j equal to the cell at -(j+1). The right boundary is zero.
Test E(X) = sum_j weight[j mod m, length-r block beginning at j],
where j>=0, all weights are nonnegative, and the all-zero block has weight 0.
The asserted descent domain is *every* X odd with F(F(X)) odd, independently
of earlier or later survival. Finite obstruction certificates are exact.
"""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog


def step(x):
    return (x >> 1) ^ (x | (x << 1))


def counts(x, radius, modulus):
    result = np.zeros(modulus * ((1 << radius) - 1), dtype=np.int64)
    mask = (1 << radius) - 1
    for j in range(x.bit_length()):
        block = (x >> j) & mask
        if block:
            result[(j % modulus) * mask + block - 1] += 1
    return result


def search(radius, modulus, bits):
    pairs = [(x, step(step(x))) for x in range(1, 1 << bits, 2)
             if step(step(x)) & 1]
    A = np.array([counts(y, radius, modulus)-counts(x, radius, modulus)
                  for x, y in pairs])
    # Minimize a uniform nonnegative relaxation alpha. alpha=0 would certify
    # descent on the finite test set; a positive optimum yields dual weights.
    matrix = np.column_stack([A, -np.ones(len(pairs), dtype=np.int64)])
    cost = np.zeros(A.shape[1] + 1)
    cost[-1] = 1
    opt = linprog(cost, A_ub=matrix, b_ub=-np.ones(len(pairs)),
                  bounds=(0, None), method='highs')
    out = dict(radius=radius, spatial_modulus=modulus, input_bits=bits,
               transitions=len(pairs), lp_status=int(opt.status),
               relaxation=float(opt.fun) if opt.success else None)
    if not opt.success:
        return out
    if opt.fun < 1e-8:
        weights = [str(Fraction(float(v)).limit_denominator(10**6))
                   for v in opt.x[:-1]]
        out['finite_descent_weights'] = weights
        out['scope'] = 'finite sample only; requires a universal proof'
        return out
    dual = -opt.ineqlin.marginals
    indices = [i for i, v in enumerate(dual) if v > 1e-9]
    coefficients = [Fraction(float(dual[i])).limit_denominator(10**6)
                    for i in indices]
    sums = [sum(c * int(A[i, j]) for c, i in zip(coefficients, indices))
            for j in range(A.shape[1])]
    verified = all(v >= 0 for v in sums) and sum(coefficients) > 0
    out['exact_dual_verified'] = verified
    out['obstruction'] = [dict(x=pairs[i][0], y=pairs[i][1], coefficient=str(c))
                          for i, c in zip(indices, coefficients)]
    out['positive_balance'] = [dict(index=j, value=str(v))
                               for j, v in enumerate(sums) if v]
    out['scope'] = ('No nonnegative additive block potential of this exact class '
                    'strictly decreases on every odd-to-odd two-step transition. '
                    'No statement about indefinitely surviving orbits.')
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--max-radius', type=int, default=6)
    parser.add_argument('--bits', type=int, default=11)
    parser.add_argument('--moduli', type=int, nargs='+', default=[1, 2])
    parser.add_argument('--output', type=Path,
                        default=Path(__file__).with_name('potential-search.json'))
    args = parser.parse_args()
    rows = []
    for modulus in args.moduli:
        for radius in range(1, args.max_radius+1):
            row = search(radius, modulus, args.bits)
            rows.append(row)
            print(json.dumps({k: row[k] for k in
                              ['radius', 'spatial_modulus', 'relaxation',
                               'exact_dual_verified'] if k in row}), flush=True)
    args.output.write_text(json.dumps(rows, indent=2)+'\n')


if __name__ == '__main__':
    main()
