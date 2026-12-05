"""Finite controls for DYADIC-DIFFERENCE-BARRIER.md using integer and rational arithmetic."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import factorial, isqrt, lcm


def population(shell):
    """Ceiling of the exact square root of (42/5) times 2^shell/shell."""
    numerator = 42 * 2**shell
    denominator = 5 * shell
    floor = isqrt(numerator // denominator)
    return floor + (denominator * floor**2 < numerator)


@lru_cache(None)
def admissible_stride(bound):
    stride, period = 1, 1
    while True:
        next_period = lcm(period, stride + 1)
        if next_period**2 > bound:
            return stride
        stride, period = stride + 1, next_period


def marks(start, last):
    points = []
    for shell in range(start, last + 1):
        width = 2**(shell - 1)
        size = population(shell) - len(points)
        period = lcm(*range(1, admissible_stride(2**shell) + 1))
        denominator = 2 * size
        for i in range(size):
            rank = len(points) + 1
            numerator = denominator * width + (2*i + 1) * width
            delta = numerator - rank * denominator
            multiple = (2*delta + denominator * period) // (2 * period * denominator)
            position = rank + period * multiple
            assert width < position <= 2*width
            assert (position - rank) % period == 0
            assert not points or points[-1] < position
            points.append(position)
        assert 61 * shell * len(points)**2 > 512 * 2**shell
    return points


def difference_checks(points, cutoff):
    tested = 0
    worst_count, worst_width, worst_stride = 0, 1, 1
    for stride in range(1, admissible_stride(cutoff) + 1):
        histogram = Counter()
        for residue in range(stride):
            group = [x for x in points if x % stride == residue]
            for i, x in enumerate(group):
                end = bisect_right(group, x + stride * cutoff, i + 1)
                for j in range(i + 1, end):
                    histogram[(group[j] - x) // stride] += 1
        first_width = lcm(*range(1, stride + 1))**2
        count = 0
        for width in range(1, cutoff + 1):
            count += histogram[width]
            if width >= first_width:
                tested += 1
                assert count <= width, (stride, width, count)
                if count * worst_width > worst_count * width:
                    worst_count, worst_width, worst_stride = count, width, stride
    return tested, Fraction(worst_count, worst_width), worst_stride, worst_width


if __name__ == '__main__':
    log_upper = Fraction(6932, 10000)
    sqrt_lower = Fraction(14142, 10000)
    assert sum(log_upper**i / factorial(i) for i in range(8)) > 2
    assert sqrt_lower**2 < 2
    assert Fraction(42, 5) * (3 - 2*sqrt_lower) * log_upper == Fraction(15612597, 15625000) < 1

    # An insufficiently delayed start genuinely fails, even on the first stride.
    negative = marks(14, 26)
    count = sum(bisect_right(negative, x + 61, i + 1) - i - 1 for i, x in enumerate(negative))
    assert count == 64 > 61
    print(f'Start 14 has {count} pairs through distance 61.')

    for start in (26, 28, 30):
        points = marks(start, 34)
        tested, maximum, stride, width = difference_checks(points, 263168)
        assert len(points) == 65150 and tested == 1658398
        print(f'Start {start}: {tested} tests on {len(points)} marks. '
              f'Maximum ratio {maximum} at stride {stride}, width {width}.')
