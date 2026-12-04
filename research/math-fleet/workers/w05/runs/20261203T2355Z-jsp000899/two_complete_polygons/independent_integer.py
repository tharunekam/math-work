"""Recheck all residual pin radii with exact dyadic and cyclotomic arithmetic."""
import json
import sys
from collections import Counter
from functools import lru_cache
from pathlib import Path

from sympy import QQ

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / 'theory'))
import uniform_ring_integer_check as I


@lru_cache(None)
def field(order):
    return QQ.cyclotomic_field(2 * order)


def exact_data(order, chord_index, theta):
    w = field(order).unit
    twice_cos = w ** theta + w ** ((-theta) % (2 * order))
    chord = 2 - w ** (2 * chord_index) - w ** ((-2 * chord_index) % (2 * order))
    return twice_cos, chord


def disjoint_count(intervals):
    chosen = []
    for lo, hi in sorted(intervals, key=lambda x: (x[1], x[0])):
        if not chosen or lo > chosen[-1][1]:
            chosen.append((lo, hi))
    return len(chosen)


def check(order):
    smaller = [a for a in range(3, order)
               if 1 <= order - a <= 23 and a < 2 * (order - a) + 5 and a + order >= 16]
    assert smaller
    target = max((order + a) // 2 for a in smaller)
    grid = list(range(0 if order % 2 else 1, order + 1, 2))
    cosines = [I.cosine(j, order) for j in grid]
    old = I.chords(order)
    stats = Counter()
    minimum = order
    for index, chord in enumerate(old, 1):
        for theta, cosine in zip(grid, cosines):
            disc = I.minus(I.plus(I.times(cosine, cosine), chord), I.ONE)
            if disc[1] < 0:
                stats['no_real_radius'] += 1
                continue
            if disc[0] <= 0:
                tc, a = exact_data(order, index, theta)
                assert not (tc * tc - 4 + 4 * a), (order, index, theta)
                radical = I.ZERO
                signs = [1]
            else:
                radical = I.sqrt(disc)
                signs = [-1, 1]
            for sign in signs:
                radius = I.plus(cosine, I.scale(radical, sign))
                if order % 2 == 0 and radius[1] < 0:
                    stats['negative_even_radius'] += 1
                    continue
                discard = False
                for special in (-1, 0, 1):
                    if not radius[0] <= special * I.E <= radius[1]:
                        continue
                    tc, a = exact_data(order, index, theta)
                    if special * special - tc * special + 1 - a:
                        continue
                    correct_branch = ((sign == -1 and special * I.E < cosine[0]) or
                                      (sign == 1 and special * I.E > cosine[1]) or
                                      not (2 * special - tc))
                    if correct_branch:
                        stats['center_or_on_circumcircle'] += 1
                        discard = True
                        break
                if discard:
                    continue
                squared = I.times(radius, radius)
                pins = [I.minus(I.plus(I.ONE, squared), I.scale(I.times(radius, c), 2))
                        for c in cosines]
                lower = disjoint_count(list(old) + pins)
                assert lower >= target, (order, index, theta, sign, lower, target)
                stats['interval_distinctness_checks'] += 1
                minimum = min(minimum, lower)
    return {'order': order, 'smaller_orders': smaller, 'target': target,
            'minimum_certified': minimum, 'stats': dict(stats), 'unresolved': []}


if __name__ == '__main__':
    for n in range(33, 74):
        print(json.dumps(check(n)), flush=True)
