"""Check both sides of a one-step frozen-prefix boundary with integer arithmetic."""
import argparse
import hashlib
import json
from pathlib import Path

import search


def bounds(points, cut, target):
    if not (64 <= cut < target <= 2 * cut):
        raise ValueError('The proposed interval does not give a linear row system')
    old = [a for a in points if a < cut]
    fixed = set(old)
    rows = {}
    for n in range(cut, target):
        old_count = sum(n - a in fixed for a in old)
        lower, upper = search.interval(n)
        columns = [n - a for a in old if n - a >= cut]
        rows[n] = ((lower - old_count + 1) // 2, (upper - old_count) // 2, columns)
    return rows


def verify(source, receipt):
    data = json.loads(receipt.read_bytes())
    if hashlib.sha256(source.read_bytes()).hexdigest() != data['source_sha256']:
        raise ValueError('Unexpected input certificate digest')
    horizon, points = search.read(source, dyadic=False)
    target, cut = data['horizon'], data['fixed_below']
    if target != horizon + 1:
        raise ValueError('Expected exactly one new row')
    rows = bounds(points, cut, target)
    coefficients = [0] * target
    required = 0
    for name, sign in [('dual_lower', 1), ('dual_upper', -1)]:
        for n, weight in data[name]:
            if type(weight) is not int or weight < 0:
                raise ValueError('Invalid dual weight')
            lower, upper, columns = rows[n]
            required += sign * weight * (lower if sign == 1 else upper)
            for j in columns:
                coefficients[j] += sign * weight
    box_max = sum(max(0, value) for value in coefficients)
    if (required, box_max) != (data['dual_required'], data['box_max']) or required <= box_max:
        raise ValueError('Weighted rows give no strict box contradiction')

    feasible = data['shorter_cut_feasible']
    smaller = feasible['fixed_below']
    if smaller != cut - 1:
        raise ValueError('The feasible and infeasible boundaries must be adjacent')
    denominator = feasible['denominator']
    if type(denominator) is not int or denominator <= 0:
        raise ValueError('Invalid common denominator')
    values = {}
    for j, numerator in feasible['nonzero']:
        if j in values or not smaller <= j < target or type(numerator) is not int or not 0 < numerator <= denominator:
            raise ValueError('Invalid nonzero fractional coordinate')
        values[j] = numerator
    for n, (lower, upper, columns) in bounds(points, smaller, target).items():
        total = sum(values.get(j, 0) for j in columns)
        if not lower * denominator <= total <= upper * denominator:
            raise ValueError(f'Fractional certificate fails at row {n}')
    print(f'H{target} parity-tightened box feasible at cut {smaller} (denominator {denominator}), '
          f'infeasible at cut {cut} (required {required} > {box_max}).')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('receipt', type=Path)
    args = parser.parse_args()
    verify(args.source, args.receipt)
