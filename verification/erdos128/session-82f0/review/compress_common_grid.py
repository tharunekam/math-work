"""Round certificate weights to a shared decimal grid, then check exactly.

Only product, half-mixture, and explicit-square weights may change. Every
facet, split, mask, pivot, and capacity-dual entry remains byte-value identical
after JSON parsing. A leaf falls back unchanged if no trial grid validates.

Original mathematical/certificate credit: W9061604 and attributed collaborators.
Compression: sess-20261211-2255-82f0. Full independent verifiers remain required.
"""
from copy import deepcopy
from fractions import Fraction as F
import argparse
import hashlib
import json
from math import lcm
from pathlib import Path
import time

import independent_packet_review as G

PAIRS = tuple((i, j) for i in range(G.N) for j in range(i, G.N))
EXPONENTS = tuple(range(0, 19)) + (20, 24, 30, 40, 60)


def product(a, b):
    return tuple(a[i]*b[j] + (a[j]*b[i] if i != j else 0) for i, j in PAIRS)


def energy(mask, pivot):
    selected = G.bits(mask)
    forms = [G.EYE[i] if selected[i] else G.ZERO for i in range(G.N)]
    forms[pivot] = tuple(F(1, 2)-x for x in selected)
    result = [F(0)]*len(PAIRS)
    for i, j in G.EDGES:
        result = [x+2*y for x, y in zip(result, product(forms[i], forms[j]))]
    return result


def nearest(q, denominator):
    assert q >= 0
    return (2*q.numerator*denominator + q.denominator) // (2*q.denominator)


def largest_remainder(weights, denominator):
    assert all(q > 0 for q in weights) and sum(weights) == 1
    whole = [q.numerator*denominator // q.denominator for q in weights]
    remainders = [q*denominator-k for q, k in zip(weights, whole)]
    remaining = denominator-sum(whole)
    assert 0 <= remaining < len(weights)
    order = sorted(range(len(weights)), key=lambda i: (-remainders[i], i))
    for i in order[:remaining]:
        whole[i] += 1
    assert sum(whole) == denominator
    return whole


def rational_metrics(values):
    values = list(values)
    if not values:
        return {'count': 0, 'max_numerator_digits': 0, 'max_denominator_digits': 0,
                'total_literal_characters': 0, 'lcm_denominator_digits': 1}
    denominator = 1
    for q in values:
        denominator = lcm(denominator, q.denominator)
    return {'count': len(values),
            'max_numerator_digits': max(len(str(abs(q.numerator))) for q in values),
            'max_denominator_digits': max(len(str(q.denominator)) for q in values),
            'total_literal_characters': sum(len(str(q)) for q in values),
            'lcm_denominator_digits': len(str(denominator))}


def erase_weights(packet):
    out = deepcopy(packet)

    def visit(node):
        if node[0] == 'b':
            visit(node[3]); visit(node[4])
            return
        assert node[0] in ('r', 'q')
        for term in node[1][0]:
            term[2] = 'WEIGHT'
        for half in node[1][1]:
            half[2] = 'WEIGHT'
        if node[0] == 'q':
            for square in node[1][2]:
                square[1] = 'WEIGHT'

    visit(out['tree'])
    return json.dumps(out, sort_keys=True, separators=(',', ':')).encode()


def compress(packet):
    alpha = F(packet['alpha'])
    assert packet['orientation'] == []
    out = deepcopy(packet)
    rows = [(tuple(-x for x in G.bits(mask)), -alpha) for mask in G.MAXIMAL]
    rows.append((tuple(int(v in G.HEAVY) for v in G.LABELS), F(1, 2)))
    leaves = []
    target = tuple(x/25 for x in product(G.ONE, G.ONE))

    def visit(node, depth):
        if node[0] == 'b':
            _, a, b, left, right = node
            b = F(b)
            rows.append((tuple(a), b)); visit(left, depth+1)
            rows[-1] = (tuple(-x for x in a), -b); visit(right, depth+1)
            rows.pop()
            return
        assert node[0] in ('r', 'q')
        terms, halves = node[1][:2]
        squares = node[1][2] if node[0] == 'q' else []
        normals = G.EYE + tuple(tuple(F(x)-b for x in a) for a, b in rows)
        coefficients = [product(normals[i], normals[j]) for i, j, _ in terms]
        coefficients += [product(tuple(map(F, normal)), tuple(map(F, normal))) for normal, _ in squares]
        coefficients += [energy(h[0], h[1]) for h in halves]
        weights = [F(t[2]) for t in terms] + [F(s[1]) for s in squares] + [F(h[2]) for h in halves]
        hstart = len(terms)+len(squares)
        assert all(q >= 0 for q in weights) and sum(weights[hstart:]) == 1
        original_residual = [t-sum(q*c[k] for q, c in zip(weights, coefficients))
                             for k, t in enumerate(target)]
        assert all(q >= 0 for q in original_residual)
        scale = 1
        for q in target:
            scale = lcm(scale, q.denominator)
        for row in coefficients:
            for q in row:
                scale = lcm(scale, q.denominator)
        targets = [int(t*scale) for t in target]
        integral = [[int(q*scale) for q in row] for row in coefficients]
        assert all(F(t, scale) == q for t, q in zip(targets, target))
        assert all(F(x, scale) == q for row, coeff in zip(integral, coefficients)
                   for x, q in zip(row, coeff))
        chosen = None
        attempts = []
        for exponent in EXPONENTS:
            denominator = 10**exponent
            mixture = largest_remainder(weights[hstart:], denominator)
            if any(x == 0 for x in mixture):
                # Keep every half/capacity record; the original verifier
                # requires a strictly positive weight for each retained half.
                attempts.append({'exponent': exponent, 'status': 'zero_half_weight'})
                continue
            nums = [nearest(q, denominator) for q in weights[:hstart]] + mixture
            residual = [t*denominator-sum(w*c[k] for w, c in zip(nums, integral))
                        for k, t in enumerate(targets)]
            negatives = sum(x < 0 for x in residual)
            attempts.append({'exponent': exponent, 'negative_residual_coefficients': negatives})
            if negatives == 0:
                new_weights = [F(w, denominator) for w in nums]
                new_residual = [F(x, scale*denominator) for x in residual]
                chosen = (exponent, denominator, new_weights, new_residual)
                break
        if chosen is None:
            exponent, denominator = None, None
            new_weights, new_residual = weights, original_residual
        else:
            exponent, denominator, new_weights, new_residual = chosen
            for term, q in zip(terms, new_weights[:len(terms)]):
                term[2] = str(q)
            for square, q in zip(squares, new_weights[len(terms):hstart]):
                square[1] = str(q)
            for half, q in zip(halves, new_weights[hstart:]):
                half[2] = str(q)
        leaves.append({'index': len(leaves), 'tag': node[0], 'depth': depth,
                       'changed': chosen is not None, 'grid_exponent': exponent,
                       'grid_denominator': str(denominator) if denominator else None,
                       'products': len(terms), 'halves': len(halves), 'squares': len(squares),
                       'before_weights': rational_metrics(weights),
                       'after_weights': rational_metrics(new_weights),
                       'before_residuals': rational_metrics(original_residual),
                       'after_residuals': rational_metrics(new_residual),
                       'source_zero_residuals': sum(x == 0 for x in original_residual),
                       'candidate_zero_residuals': sum(x == 0 for x in new_residual),
                       'attempts': attempts})

    visit(out['tree'], 0)
    before_scope, after_scope = erase_weights(packet), erase_weights(out)
    assert before_scope == after_scope
    return out, {'leaves': leaves,
                 'scope_and_capacity_skeleton_sha256': hashlib.sha256(before_scope).hexdigest(),
                 'all_nonweight_data_unchanged': True,
                 'all_half_weights_strictly_positive': True,
                 'zero_weight_half_records_removed': 0}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--input', required=True, type=Path)
    cli.add_argument('--output', required=True, type=Path)
    cli.add_argument('--report', required=True, type=Path)
    args = cli.parse_args()
    start = time.perf_counter()
    raw = args.input.read_bytes()
    packet = json.loads(raw)
    candidate, report = compress(packet)
    new = json.dumps(candidate, separators=(',', ':')).encode()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_bytes(new)
    leaves = report['leaves']
    summary = {'status': 'EXACT_RESIDUAL_CANDIDATE_REQUIRES_FULL_VERIFIERS',
               'alpha': packet['alpha'], 'leaves': len(leaves),
               'leaves_on_common_grid': sum(x['changed'] for x in leaves),
               'fallback_leaves': sum(not x['changed'] for x in leaves),
               'grid_exponents': {str(k): sum(x['grid_exponent'] == k for x in leaves)
                                  for k in EXPONENTS if any(x['grid_exponent'] == k for x in leaves)},
               'input_bytes': len(raw), 'output_bytes': len(new),
               'input_sha256': hashlib.sha256(raw).hexdigest(),
               'output_sha256': hashlib.sha256(new).hexdigest(),
               'weight_literal_characters_before': sum(x['before_weights']['total_literal_characters'] for x in leaves),
               'weight_literal_characters_after': sum(x['after_weights']['total_literal_characters'] for x in leaves),
               'residual_literal_characters_before': sum(x['before_residuals']['total_literal_characters'] for x in leaves),
               'residual_literal_characters_after': sum(x['after_residuals']['total_literal_characters'] for x in leaves),
               'max_residual_denominator_digits_before': max(x['before_residuals']['max_denominator_digits'] for x in leaves),
               'max_residual_denominator_digits_after': max(x['after_residuals']['max_denominator_digits'] for x in leaves),
               'seconds': time.perf_counter()-start}
    report.update(summary=summary, compressor_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_bytes((json.dumps(report, indent=2)+'\n').encode())
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
