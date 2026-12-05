"""Replay a one-step frozen-prefix threshold with exact integer arithmetic.

Usage: python3 verify_frozen_threshold.py DONOR WITNESS EXCLUSION

The exclusion must fix precisely one more bit than the longest prefix shared by
DONOR and WITNESS. A binary split tree supplies a contradiction on each leaf.
This checker uses only the Python standard library.
"""
import argparse
from collections import Counter
from functools import lru_cache
import hashlib
import json
from math import isqrt
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    raw = path.read_bytes()
    return json.loads(raw), hashlib.sha256(raw).hexdigest()


def interval(n):
    level = (n + 1).bit_length() - 1
    root = isqrt(level)
    radius = 2 * (root + (root * root != level))
    return 2 * level - radius, 2 * level + radius


def recount(path):
    obj, digest = read_json(path)
    require(obj.get('schema') == 1 and obj.get('target') == 'e66-log2-v1', 'unexpected target')
    horizon = obj['horizon']
    elements = obj['elements']
    require(type(horizon) is int and horizon >= 64, 'invalid horizon')
    require(all(type(a) is int and 0 <= a < horizon for a in elements), 'invalid element')
    support = set(elements)
    require(elements == sorted(support), 'invalid support ordering or repetition')
    histogram = Counter()
    for n in range(64, horizon):
        # Each a contributes exactly one ordered pair when its complement is present.
        value = sum(n - a in support for a in elements)
        low, high = interval(n)
        require(low <= value <= high, f'{path.name}: row {n} has count {value}')
        histogram[value] += 1
    require(sum(histogram.values()) == horizon - 64, 'incomplete row census')
    return support, {'sha256': digest, 'horizon': horizon, 'elements': len(elements),
                     'rows': sum(histogram.values()), 'ordered_count_histogram': dict(sorted(histogram.items()))}


def verify_exclusion(head, cut, horizon, tree):
    # Every pair involving a free bit contains exactly one frozen element, since
    # the sum of two free indices is at least 2*cut >= horizon.
    require(64 <= cut < horizon <= 2 * cut, 'nonlinear suffix')
    width = horizon - cut
    frozen = {a for a in head if a < cut}
    partner_offsets = [a for a in frozen if a < width]
    lower = []
    upper = []
    for n in range(cut, horizon):
        fixed_pairs = sum(n - a in frozen for a in frozen)
        lo, hi = interval(n)
        # Twice a mixed-pair count is even. These are ceil((lo-f)/2) and floor((hi-f)/2).
        lower.append(-((fixed_pairs - lo) // 2))
        upper.append((hi - fixed_pairs) // 2)

    @lru_cache(maxsize=None)
    def reversed_offsets(bits):
        return sum(1 << (bits * (width - 1 - a)) for a in partner_offsets)

    def leaf(node, fixed):
        require(set(node) == {'lower', 'upper', 'required', 'box_max'}, 'unexpected leaf fields')
        require(type(node['required']) is int and type(node['box_max']) is int, 'invalid asserted bounds')
        terms = []
        required = 0
        total = 0
        for field, limits, sign in [('lower', lower, 1), ('upper', upper, -1)]:
            weights = {}
            for row, weight in node[field]:
                require(type(row) is int and cut <= row < horizon, 'leaf row outside the suffix')
                require(type(weight) is int and weight > 0 and row not in weights, 'invalid multiplier')
                weights[row] = weight
                total += weight
                required += sign * weight * limits[row - cut]
            terms.append(weights)
        # The signed coefficient of a free bit x[cut+j] is the correlation
        # sum_a (low_weight[cut+j+a] - high_weight[cut+j+a]). Compute the two
        # nonnegative correlations by integer polynomial multiplication. Digits
        # are byte-aligned and wider than every possible coefficient, so no carries occur.
        digit_bytes = max(1, (total.bit_length() + 7) // 8)
        bits = 8 * digit_bytes
        kernel = reversed_offsets(bits)
        outputs = []
        for weights in terms:
            encoded = sum(w << (bits * (r - cut)) for r, w in weights.items())
            relevant = (encoded * kernel) >> (bits * (width - 1))
            outputs.append(relevant.to_bytes(width * digit_bytes, 'little'))
        center_twice = 0
        radius_twice = 0
        for j in range(width):
            sl = slice(j * digit_bytes, (j + 1) * digit_bytes)
            coeff = int.from_bytes(outputs[0][sl], 'little') - int.from_bytes(outputs[1][sl], 'little')
            if cut + j in fixed:
                center_twice += 2 * coeff * fixed[cut + j]
            else:
                # An unfixed bit ranges over [0,1]; c*x spans a segment with
                # midpoint c/2 and radius |c|/2.
                center_twice += coeff
                radius_twice += abs(coeff)
        maximum_twice = center_twice + radius_twice
        require(maximum_twice == 2 * node['box_max'] and required == node['required'],
                'recomputed linear bound disagrees with receipt')
        require(2 * required > maximum_twice, 'non-strict leaf contradiction')
        return required - maximum_twice // 2

    leaves = 0
    deepest = 0
    smallest_gap = None
    # Carry explicit immutable path values down both children of every binary split.
    todo = [(tree, {})]
    while todo:
        node, fixed = todo.pop()
        deepest = max(deepest, len(fixed))
        if 'split' not in node:
            gap = leaf(node, fixed)
            leaves += 1
            smallest_gap = gap if smallest_gap is None else min(smallest_gap, gap)
            continue
        require(set(node) == {'split', 'zero', 'one'}, 'incomplete partition')
        j = node['split']
        require(type(j) is int and cut <= j < horizon and j not in fixed, 'invalid split')
        todo.append((node['one'], fixed | {j: 1}))
        todo.append((node['zero'], fixed | {j: 0}))
    return {'leaves': leaves, 'internal_nodes': leaves - 1, 'maximum_split_depth': deepest,
            'minimum_integer_contradiction_gap': smallest_gap}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for label in ['donor', 'witness', 'exclusion']:
        parser.add_argument(label, type=Path)
    args = parser.parse_args()
    donor, d = recount(args.donor)
    witness, w = recount(args.witness)
    cert, cert_hash = read_json(args.exclusion)
    horizon = cert['horizon']
    cut = cert['fixed_below']
    require(type(horizon) is int and type(cut) is int, 'invalid certificate indices')
    require(cert['source_sha256'] == d['sha256'], 'exclusion is bound to another donor')
    require(horizon == d['horizon'] + 1 and w['horizon'] >= horizon, 'incompatible horizons')
    witness = {i for i in witness if i < horizon}
    disagreements = sorted(donor ^ witness)
    require(disagreements and disagreements[0] == cut - 1, 'positive and negative endpoints are not adjacent')
    result = verify_exclusion(donor, cut, horizon, cert['tree'])
    receipt = {'verified': True, 'donor': d, 'witness': w, 'horizon': horizon,
               'first_difference': disagreements[0], 'first_difference_donor_bit': int(disagreements[0] in donor),
               'first_difference_witness_bit': int(disagreements[0] in witness),
               'total_different_bits_below_horizon': len(disagreements), 'maximum_frozen_prefix': cut - 1,
               'excluded_frozen_prefix': cut, 'exclusion_sha256': cert_hash, 'tree': result}
    print(json.dumps(receipt, indent=2))


if __name__ == '__main__':
    main()
