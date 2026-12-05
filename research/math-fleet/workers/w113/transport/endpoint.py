"""Exact sparse-half optimum on the registered 13-vertex Vega graph.

Give 13 nonnegative integer masses, in pentagon order then exterior order.
The returned half is expressed over twice the input mass sum. All comparisons
are integer comparisons. Rational input vectors can be cleared of denominators.
"""
from fractions import Fraction
import json
import sys

def adjacent(i, j):
    if i > j:
        return adjacent(j, i)
    if j < 5:
        return (j - i) % 5 in (2, 3)
    if i < 5:
        return j - 5 in ((0, 3), (1, 4), (2, 5))[i // 2]
    a, b = i - 5, j - 5
    return ((b < 6 and b - a in (1, 5))
            or (b == 6 and a in (0, 2, 4))
            or (b == 7 and a in (1, 3, 5, 6)))

def optimum(w):
    if len(w) != 13 or any(type(x) is not int or x < 0 for x in w) or sum(w) <= 0:
        raise ValueError("expected 13 nonnegative integer masses with positive sum")
    total = sum(w)
    cap = [2 * x for x in w]
    neighbors = [sum(1 << j for j in range(13) if adjacent(i, j)) for i in range(13)]
    size = 1 << 13
    mass, energy = [0] * size, [0] * size
    best, witness = None, None
    for mask in range(size):
        if mask:
            bit = mask & -mask
            i = bit.bit_length() - 1
            rest = mask ^ bit
            mass[mask] = mass[rest] + cap[i]
            energy[mask] = energy[rest] + 2 * cap[i] * mass[neighbors[i] & rest]
        remaining = total - mass[mask]
        if remaining < 0:
            continue
        for j in range(13):
            if mask >> j & 1 or cap[j] < remaining:
                continue
            score = energy[mask] + 2 * remaining * mass[neighbors[j] & mask]
            if best is None or score < best:
                best = score
                witness = [cap[k] if mask >> k & 1 else remaining if k == j else 0 for k in range(13)]
    assert witness is not None and sum(witness) == total
    assert all(0 <= v <= c for v, c in zip(witness, cap))
    assert best == sum(witness[i] * witness[j] for i in range(13) for j in range(13) if adjacent(i, j))
    value = Fraction(best, (2 * total) ** 2)
    return {'weights': w, 'witness_numerators': witness, 'denominator': 2 * total,
            'ordered_energy': str(value), 'total_variation_radius': str(Fraction(1, 25) - value)}

if __name__ == '__main__':
    inputs = [list(map(int, sys.argv[1:]))] if sys.argv[1:] else [
        [8] * 5 + [5] * 8, [1] * 13, [1] * 5 + [2] * 8, [0] * 5 + [1] * 8]
    print(json.dumps([optimum(weights) for weights in inputs], indent=2))
