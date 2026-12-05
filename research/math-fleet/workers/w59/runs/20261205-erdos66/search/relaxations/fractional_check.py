"""Check a rational solution to the parity-rounded dyadic extension constraints."""
import argparse
import json
import math
from pathlib import Path


def verify(path):
    data = json.loads(path.read_text())
    weights = data['upper_numerators']
    low = data['low']
    denominator = data['denominator']
    middle = len(weights)
    if type(denominator) is not int or denominator < 1:
        raise ValueError('expected a positive integer denominator')
    if data['horizon'] != 2 * middle or middle < 64:
        raise ValueError('incorrect dyadic window')
    if any(type(x) is not int or not 0 <= x < middle for x in low) or low != sorted(set(low)):
        raise ValueError('invalid frozen summands')
    if any(type(x) is not int or not 0 <= x <= denominator for x in weights):
        raise ValueError('extension weights must lie between zero and one')
    old_counts = [0] * (2 * middle)
    mixed = [0] * middle
    for x in low:
        for y in low:
            old_counts[x + y] += 1
        for j in range(middle - x):
            mixed[x + j] += weights[j]
    for n in range(64, 2 * middle):
        level = (n + 1).bit_length() - 1
        radius = 2 * (1 + math.isqrt(level - 1))
        lower = 2 * level - radius
        upper = 2 * level + radius
        if n < middle:
            good = lower <= old_counts[n] <= upper
        else:
            required = (lower - old_counts[n] + 1) // 2
            allowed = (upper - old_counts[n]) // 2
            good = required * denominator <= mixed[n - middle] <= allowed * denominator
        if not good:
            raise ValueError(f'failed row {n}')
    fractional = sum(0 < v < denominator for v in weights)
    print(f'{path}: verified rows 64..{2 * middle - 1}, denominator {denominator}, '
          f'{fractional} nonintegral extension weights')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate', type=Path)
    verify(parser.parse_args().certificate)
