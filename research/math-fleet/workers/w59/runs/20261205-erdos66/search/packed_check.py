"""Verify each ordered-pair count by carry-free integer polynomial multiplication."""
import argparse
import json
import math
from pathlib import Path


def verify(path):
    cert = json.loads(path.read_text())
    if cert['schema'] != 1 or cert['target'] != 'e66-log2-v1':
        raise ValueError('unsupported certificate')
    horizon = cert['horizon']
    points = cert['elements']
    if type(horizon) is not int or horizon < 64 or not isinstance(points, list):
        raise ValueError('invalid horizon or elements')
    if any(type(x) is not int or not 0 <= x < horizon for x in points):
        raise ValueError('elements must be integers in the certificate interval')
    if sorted(set(points)) != points:
        raise ValueError('elements must be strictly increasing')
    # Each coefficient of the square is at most the number of possible first summands.
    # Base 2**width therefore exceeds every coefficient, including those past the horizon.
    width = max(1, len(points).bit_length())
    encoded = sum(1 << (width * x) for x in points)
    square = encoded * encoded
    mask = (1 << width) - 1
    tail = square >> (64 * width)
    worst = 0
    for n in range(64, horizon):
        count = tail & mask
        tail >>= width
        level = (n + 1).bit_length() - 1
        error = abs(count - 2 * level)
        if error > 2 * (1 + math.isqrt(level - 1)):
            raise ValueError(f'row {n}: count {count} falls outside the required band')
        worst = max(worst, error)
    print(f'{path}: verified rows 64..{horizon-1}, {len(points)} elements, maximum absolute error {worst}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('files', type=Path, nargs='+')
    for path in parser.parse_args().files:
        verify(path)
