"""Exhaust the permitted binary roundings on a selected set of representation rows."""
import argparse
from collections import Counter
import json
import math
from pathlib import Path

from fractional_check import verify


def check(solution, core):
    verify(solution)
    data = json.loads(solution.read_text())
    offsets = json.loads(core.read_text())['row_offsets']
    weights = data['upper_numerators']
    denominator = data['denominator']
    low = set(data['low'])
    middle = len(weights)
    if any(type(j) is not int or not 0 <= j < middle for j in offsets):
        raise ValueError('invalid row offset')
    fractional = [j for j, v in enumerate(weights) if 0 < v < denominator]
    positions = {j: i for i, j in enumerate(fractional)}
    constraints = []
    for s in offsets:
        n = middle + s
        level = (n + 1).bit_length() - 1
        radius = 2 * (1 + math.isqrt(level - 1))
        old = sum(n - x in low for x in low)
        summands = [s - x for x in low if x <= s]
        fixed = sum(weights[j] == denominator for j in summands)
        mask = sum(1 << positions[j] for j in summands if j in positions)
        lower = (2 * level - radius - old + 1) // 2 - fixed
        upper = (2 * level + radius - old) // 2 - fixed
        constraints.append((mask, lower, upper))

    nodes = 0

    def possible(ones, zeros):
        nonlocal nodes
        nodes += 1
        while True:
            forced_ones = forced_zeros = 0
            priorities = Counter()
            for mask, lower, upper in constraints:
                chosen = (mask & ones).bit_count()
                undecided = mask & ~(ones | zeros)
                count = undecided.bit_count()
                if chosen > upper or chosen + count < lower:
                    return False
                if count and chosen == upper:
                    forced_zeros |= undecided
                elif count and chosen + count == lower:
                    forced_ones |= undecided
                elif chosen < lower:
                    slack = min(chosen + count - lower, upper - chosen)
                    weight = 1 << (7 - min(7, slack))
                    while undecided:
                        bit = undecided & -undecided
                        priorities[bit] += weight
                        undecided ^= bit
            if forced_ones & forced_zeros:
                return False
            if forced_ones | forced_zeros:
                ones |= forced_ones
                zeros |= forced_zeros
                continue
            if not priorities:
                return True
            bit, _ = priorities.most_common(1)[0]
            return possible(ones | bit, zeros) or possible(ones, zeros | bit)

    if possible(0, 0):
        raise ValueError('a compatible assignment satisfies these selected rows')
    print(f'{core}: {len(offsets)} rows exclude all roundings of {len(fractional)} '
          f'fractional entries with integral entries fixed ({nodes} search nodes)')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('solution', type=Path)
    parser.add_argument('core', type=Path)
    args = parser.parse_args()
    check(args.solution, args.core)
