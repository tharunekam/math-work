"""Replay the dyadic Sidon block construction for every scale from 0 through 123."""

from math import isqrt

from arc_horizon import WIDTH, earlier_blocks
from review_bands import certificate, required_count


P = 775_000_000_000_019
C = 376_000_000_000_000
Q = 2 * P
LAST = 123


def ceildiv(x, y):
    return -(-x // y)


def eligible_runs(left, right, b):
    """Return all integer intervals with (4t²+bt) mod Q < C."""
    assert abs(b) <= 4 and b % 2 == 1 and left <= 0 <= right
    f = lambda t: 4 * t * t + b * t
    # f is nonnegative at every integer and convex, so its maximum is at an endpoint.
    assert all(4 * abs(t) >= abs(b) for t in (-1, 1))
    pieces = []
    for band in range(max(f(left), f(right)) // Q + 1):
        # (8t+b)² = 16 f(t) + b². Both signed roots are possible.
        low_squared = 16 * band * Q + b * b
        high_squared = 16 * (band * Q + C - 1) + b * b
        low = isqrt(low_squared - 1) + 1
        high = isqrt(high_squared)
        for lo, hi in ((-high, -low), (low, high)):
            first = max(left, ceildiv(lo - b, 8))
            last = min(right, (hi - b) // 8)
            if first <= last:
                assert band * Q <= f(first) < band * Q + C
                assert band * Q <= f(last) < band * Q + C
                pieces.append((first, last))
    pieces.sort()
    assert all(a[1] < b[0] for a, b in zip(pieces, pieces[1:]))
    return pieces


def check_special(sizes):
    intervals = []
    counts = []
    for j, k in ((72, 4), (73, 1), (74, 2), (75, 3)):
        center = (2 * k * P + 3) // 8
        b = 8 * center + 1 - 2 * k * P
        if j <= 73:
            left = -(sizes[j] // 2)
            right = left + sizes[j] - 1
        elif j == 74:
            left, right = -40_000_000, 10_000_000
        else:
            left, right = -90_000_000, 10_000_000
        runs = eligible_runs(left, right, b)
        supply = sum(hi - lo + 1 for lo, hi in runs)
        assert supply >= sizes[j]
        assert C * (right - left) + C - 1 < 1 << j
        largest_step = max(abs(8 * left + b + 4), abs(8 * right + b + 4))
        assert C - largest_step > WIDTH and Q - largest_step > C - 1
        assert 0 <= center + left <= center + right < Q
        intervals.append((center + left, center + right))
        counts.append(supply)
    assert counts == [12_549_211, 17_277_159, 25_270_444, 37_231_699]
    print(f'Scales 72–75, eligible marks: {counts}.')
    return intervals


def check_short(sizes, intervals):
    full = (C * (Q - 1) + C - 1).bit_length()
    assert full == 99
    # The first special interval straddles P, separating these fresh windows
    # from its two residue-class components near 0 and P−1.
    first = intervals[0][1] - P + 1
    assert intervals[0][0] < P <= intervals[0][1] and first > 0
    start = first
    margins = []
    for j in range(76, full):
        length = (sizes[j] - 1) * Q // C + 1
        assert ceildiv(length * C, Q) >= sizes[j]
        margins.append((1 << j) - 1 - (C * (length - 1) + C - 1))
        start += length
    assert min(margins) == 5_528_153_621_914_323_419_136
    assert 8 * (start - 1) + 5 < Q - (C - 1)
    assert start < intervals[1][0] <= intervals[1][1] < intervals[2][0]
    assert intervals[2][1] < intervals[3][0] <= intervals[3][1] < intervals[0][0]
    assert first == 6_274_606 and start == 833_894_346_545
    print(f'Scales 76–98, physical ranks [{first:,}, {start:,}), minimum spare span {min(margins):,}.')
    return full


def check_full(sizes, full):
    threshold = C - WIDTH
    used = sum(sizes[72:full])
    free = P - used
    assert used == 202_371_510_307 and free == 774_797_628_489_712
    margins = []
    for j in range(LAST, full - 1, -1):
        width = min(C, 2 * free + threshold)
        assert 0 < threshold <= width <= C < P and threshold % 2 == width % 2 == 0
        assert C * (Q - 1) + width - 1 < 1 << j
        # In [threshold,width) the odd decrements cost 1+3+...+(2n−1)
        # per lift, where n=(width−threshold)/2. There are at most two lifts.
        n = (width - threshold) // 2
        capacity = ceildiv(free * width - n * n, P)
        assert capacity >= sizes[j]
        margins.append((capacity - sizes[j], j, free, width, capacity))
        free -= sizes[j]
    row = min(margins)
    assert row == (560_089_161_658, 115, 85_701_871_830_613,
                   225_403_743_661_226, 15_448_660_534_354)
    assert free == 32_799_248_006_395
    print(f'Scales 99–123, minimum surplus {row[0]:,} at {row[1]}, remaining classes {free:,}.')


def verify():
    sizes = [required_count(j) for j in range(LAST + 1)]
    certs = {}
    earlier_blocks(sizes, certs)
    certificate(P, certs)
    assert P % 2 == 1 and C % 2 == 0 and C > WIDTH
    assert 2 * C - (C - 1) > WIDTH
    intervals = check_special(sizes)
    full = check_short(sizes, intervals)
    check_full(sizes, full)
    assert len(sizes) == 124 and sizes[-1] == 208_701_085_205_325
    assert sum(sizes) == 742_200_785_480_940
    print(f'{len(sizes)} scales, total {sum(sizes):,}, largest block {sizes[-1]:,}.')
    print(f'Lucas certificate for p: {certs[P]}.')


if __name__ == '__main__':
    verify()
