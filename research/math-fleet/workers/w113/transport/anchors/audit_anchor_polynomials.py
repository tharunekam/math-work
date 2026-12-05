"""Compare the 13 Lean neighbor masks, 28-term cost and 1,776 literal anchors exactly."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations_with_replacement
from pathlib import Path
import argparse
import json
import re


def require(test, message):
    if not test:
        raise ValueError(message)


def audit(bridge, numbers):
    mask_text = re.search(r'^def masks .*? := #\[([^\]]+)\]$', bridge, re.M)[1]
    masks = [int(k) for k in mask_text.split(',')]
    require(len(masks) == 13 and all(0 <= m < 8192 for m in masks), '13 binary adjacency rows')
    cost = re.search(r'^def orderedCost .*? := (.+)$', numbers, re.M)[1]
    factor = re.fullmatch(r'2 \* \((.*)\)', cost)
    require(factor is not None, 'the submitted cost uses a doubled edge sum')
    edges = []
    for term in factor[1].split(' + '):
        edge = re.fullmatch(r'coord x (\d+) \* coord x (\d+)', term)
        require(edge is not None, 'unexpected cost monomial')
        i, j = map(int, edge.groups())
        require(0 <= i < j < 13, 'cost edges use increasing valid indices')
        edges.append((i, j))
    require(len(edges) == len(set(edges)) == 28, 'each arithmetic edge occurs once')
    forms = {}
    for line in bridge.splitlines():
        if not line.startswith('private theorem row'):
            continue
        match = re.fullmatch(r'private theorem row(\d+) .*? = v (\d+) \* \(([^)]+)\) := by', line)
        require(match is not None, 'unexpected neighbor polynomial')
        i, pivot = map(int, match.groups()[:2])
        require(i == pivot and i not in forms, 'signed row index')
        factors = [re.fullmatch(r'v (\d+)', t) for t in match[3].split(' + ')]
        require(all(factors), 'unexpected neighbor term')
        forms[i] = [int(term[1]) for term in factors]
    require(set(forms) == set(range(13)), '13 declared neighbor polynomials')
    adjacency = Counter()
    for i, m in enumerate(masks):
        adjacent = [j for j in range(13) if m & (1 << j)]
        require(adjacent == forms[i], f'row polynomial {i} differs')
        for j in adjacent:
            require(i != j and masks[j] & (1 << i), f'asymmetric or diagonal edge {i},{j}')
            adjacency[tuple(sorted((i, j)))] += 1
    coeffs = [(i, j, adjacency[i, j]) for i, j in combinations_with_replacement(range(13), 2)]
    require(all(value == 2 * ((i, j) in edges) for i, j, value in coeffs), 'coefficient mismatch')
    anchor_pattern = r'⟨(\d+), #\[([^\]]+)\], #\[([^\]]+)\]⟩'
    anchors = re.findall(anchor_pattern, numbers)
    require(len(anchors) == numbers.count('⟨') == 1776, 'literal anchor count')
    costs = []
    for index, (denominator, center, numerator) in enumerate(anchors):
        d, x, s = int(denominator), list(map(int, center.split(','))), list(map(int, numerator.split(',')))
        require(d > 0 and len(x) == len(s) == 13, f'anchor {index} shape')
        require(sum(x) == d and 2 * sum(s) == d, f'anchor {index} mass')
        require(all(0 <= a <= b for a,b in zip(s,x)), f'anchor {index} capacities')
        left = sum(s[i] * s[j] for i in range(13) for j in range(13) if masks[i] >> j & 1)
        right = 2 * sum(s[i] * s[j] for i,j in edges)
        require(left == right and 121 * left <= 4 * d**2, f'anchor {index} edge cost')
        costs.append(Fraction(left, d**2))
    peak = max(costs)
    radius = Fraction(42, 3025)
    bound = Fraction(4, 121) + radius / 2
    require(bound == Fraction(1, 25), 'radius arithmetic')
    return {
        'bridge_lean_sha256': sha256(bridge.encode()).hexdigest(),
        'numbers_lean_sha256': sha256(numbers.encode()).hexdigest(),
        'masks': masks, 'unordered_edges': edges, 'quadratic_coefficients': coeffs,
        'verified_neighbor_polynomials': len(forms), 'ordered_edges': sum(adjacency.values()),
        'anchors':len(anchors), 'checked_coordinate_capacities':13*len(anchors),
        'minimum_ordered_cost':str(min(costs)), 'maximum_ordered_cost':str(peak),
        'maximum_cost_anchor_indices_zero_based':[i for i,c in enumerate(costs) if c == peak],
        'radius':str(radius), 'ordered_cost_plus_half_radius':str(bound),
        'scope':'arithmetic identity and literal witness audit'
    }


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('bridge', type=Path)
    p.add_argument('numbers', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    result = audit(args.bridge.read_text(), args.numbers.read_text())
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print(result['anchors'], result['minimum_ordered_cost'], result['maximum_ordered_cost'])
