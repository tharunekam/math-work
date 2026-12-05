"""Verify that a frozen prefix has no binary completion, using a split tree of exact row inequalities."""
import argparse
import hashlib
import json
from pathlib import Path

import search
from verify_fractional_boundary import bounds


def verify(source, certificate):
    proof = json.loads(certificate.read_text())
    if hashlib.sha256(source.read_bytes()).hexdigest() != proof['source_sha256']:
        raise ValueError('source digest differs')
    initial, points = search.read(source, dyadic=False)
    target = proof['horizon']
    cut = proof['fixed_below']
    if target != initial + 1 or not 64 <= cut < target <= 2 * cut:
        raise ValueError('invalid one-step parameters')
    rows = bounds(points, cut, target)
    leaves = 0

    def walk(node, fixed):
        nonlocal leaves
        if 'split' in node:
            if set(node) != {'split', 'zero', 'one'}:
                raise ValueError('incorrect internal node shape')
            j = node['split']
            if type(j) is not int or j in fixed or not cut <= j < target:
                raise ValueError('invalid or repeated binary split')
            for field, value in [('zero', 0), ('one', 1)]:
                walk(node[field], {**fixed, j: value})
            return
        if set(node) != {'lower', 'upper', 'required', 'box_max'}:
            raise ValueError('incorrect leaf shape')
        coefficients = [0] * (target - cut)
        required = 0
        for side, sign in [('lower', 1), ('upper', -1)]:
            seen = set()
            for n, weight in node[side]:
                if type(n) is not int or n not in rows or n in seen or type(weight) is not int or weight <= 0:
                    raise ValueError('invalid weighted row')
                seen.add(n)
                low, high, columns = rows[n]
                required += sign * weight * (low if sign == 1 else high)
                for j in columns:
                    coefficients[j-cut] += sign * weight
        maximum = sum(coeff * fixed[j] if j in fixed else max(0, coeff)
                      for j, coeff in enumerate(coefficients, cut))
        if required != node['required'] or maximum != node['box_max'] or required <= maximum:
            raise ValueError('leaf does not exclude its fixed subcube')
        leaves += 1

    walk(proof['tree'], {})
    print(f'H{target} infeasible for binary completion at cut {cut}; checked {leaves} exact dual leaves.')
    return leaves


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('certificate', type=Path)
    args = parser.parse_args()
    verify(args.source, args.certificate)
