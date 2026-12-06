"""Replay a 123-scale dyadic Sidon block certificate using exact integer arithmetic."""

from math import comb, isqrt

from review_bands import certificate, required_count, seed


CYCLIC_PRIME = 34_500_001
WIDTH = 322_000_000_000_000
SLOPE = 376_000_000_000_000
PRIME = 570_000_000_000_029
ARC = SLOPE // 2
LAST = 122
CYCLIC_ORDER = (71, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57,
                42, 56, 43, 55, 54, 44, 53, 45, 52, 46, 51, 50, 47, 49, 48)


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def earlier_blocks(sizes, certs):
    blocks = seed()
    assert len(blocks) == 23 and all(len(b) == sizes[j] for j, b in enumerate(blocks))
    width = max(b[-1] - b[0] for b in blocks)
    assert width == 29
    for first, last, prime in ((23, 28, 67), (29, 41, 3067)):
        certificate(prime, certs)
        assert width < prime
        start = 0
        for j in range(first, last + 1):
            end = start + sizes[j] - 1
            assert end < prime
            span = 2 * prime * (end - start) + pow(end, 2, prime) - pow(start, 2, prime)
            assert 0 <= span < 1 << j
            width = max(span, width)
            start = end + 1
    assert width == 4_918_589 and width <= WIDTH
    q = CYCLIC_PRIME
    certificate(q, certs)
    modulus = q * (q - 1)
    edges = sum(comb(size, 2) for size in sizes[:42])
    free = q - 1
    assert sorted(CYCLIC_ORDER) == list(range(42, 72))
    margins = []
    for j in CYCLIC_ORDER:
        alpha = max(free - edges, ceiling(free * free, free + 2 * edges))
        arc = min(modulus, WIDTH + 1, 1 << j)
        guaranteed = ceiling(arc * alpha, modulus)
        assert guaranteed >= sizes[j] and arc - 1 <= WIDTH and arc - 1 < 1 << j
        margins.append((guaranteed - sizes[j], j))
        free -= sizes[j]
    assert edges == 716_791 and min(margins) == (1234, 42) and free == 1_015_846
    print(f'Cyclic prefix through 71: D={edges:,}, least surplus={min(margins)}, '
          f'remaining ranks={free:,}, diameter bound={WIDTH:,}.')


def initial_slope_blocks(sizes):
    p, c, h = PRIME, SLOPE, ARC
    assert p % 4 == 1 and 2 * (h - 1) < c and 2 * c - (h - 1) > WIDTH
    k72, k73 = sizes[72:74]
    assert (k72 - 1) ** 2 < h and c > WIDTH
    span72 = c * (k72 - 1) + (k72 - 1) ** 2
    assert span72 < 1 << 72

    center = (p - 1) // 2
    shift = (3 * p + 1) // 4
    left = -(k73 // 2)
    right = left + k73 - 1
    centered_spread = max(left * (left - 1), right * (right - 1))
    assert 4 * shift == 3 * p + 1 and center * center % p == shift
    assert left <= 0 <= 1 <= right and shift + centered_spread < p and centered_spread < h
    span73 = c * (right - left) + right * (right - 1) - left * (left - 1)
    assert 0 <= span73 < 1 << 73 and c + 2 * left > WIDTH

    # A suffix of length limit has span <= c*(limit-1) + h-1.
    limit = ((1 << 74) - h) // c + 1
    assert k72 - 1 < center + left <= center + right < p - limit
    assert c - 2 * limit + 1 > WIDTH and c * (limit - 1) + h - 1 < 1 << 74
    pieces = []
    for n in range(limit * limit // p + 1):
        low = 1 if n == 0 else isqrt(n * p - 1) + 1
        high = min(limit, isqrt(n * p + h - 1))
        if low <= high:
            assert n * p <= low ** 2 <= high ** 2 < n * p + h
            pieces.append((low, high))
    candidates = sum(high - low + 1 for low, high in pieces)
    assert limit == 50_237_941 and candidates == 24_189_803 and candidates >= sizes[74]
    print(f'Special blocks: spans 72={span72:,}, 73={span73:,}; '
          f'74 has {candidates:,} candidates for {sizes[74]:,} places in {len(pieces)} pieces.')
    return center + left


def remaining_slope_blocks(sizes, center_start):
    p, c, h = PRIME, SLOPE, ARC
    full = (c * (p - 1) + h - 1).bit_length()
    assert full == 98
    start = sizes[72]
    short_margins = []
    for j in range(75, full):
        length = (sizes[j] - 1) * p // h + 1
        end = start + length - 1
        assert end < center_start and 2 * end + 1 < p - (h - 1)
        assert ceiling(length * h, p) >= sizes[j]
        margin = (1 << j) - 1 - (c * (length - 1) + h - 1)
        assert margin >= 0
        short_margins.append((margin, j))
        start = end + 1
    print(f'Short windows 75–{full-1}: smallest spare span={min(short_margins)}; '
          f'first unused rank beyond windows={start:,}.')

    # Only selected ranks are occupied. Unselected ranks in a reserved short window
    # may be used by the full-span stages, where adjacency is checked afresh.
    free = p - sum(sizes[72:full])
    starting_free = free
    threshold = c - WIDTH
    assert 0 < threshold < h
    margins = []
    for j in range(LAST, full - 1, -1):
        w = min(h, free + threshold)
        tail = max(0, w - threshold)
        cost = tail * (tail + 1) // 2
        lower = ceiling(free * w - cost, p)
        assert 1 <= w <= h and c * (p - 1) + w - 1 < 1 << j
        assert lower >= sizes[j]
        margins.append((lower - sizes[j], j, lower, w, free))
        free -= sizes[j]
    margin, j, guaranteed, w, previous_free = min(margins)
    assert (margin, j) == (380_746_982_823, 116)
    assert free == 36_500_333_211_730
    print(f'Full windows {full}–{LAST}: initial free ranks={starting_free:,}; '
          f'least surplus={margin:,} at {j}, guaranteed={guaranteed:,}, '
          f'arc size={w:,}, available ranks={previous_free:,}; final free={free:,}.')


def verify():
    sizes = [required_count(j) for j in range(LAST + 1)]
    certs = {}
    earlier_blocks(sizes, certs)
    certificate(PRIME, certs)
    center_start = initial_slope_blocks(sizes)
    remaining_slope_blocks(sizes, center_start)
    assert sum(sizes) == 533_499_700_275_615 and sizes[-1] == 149_963_775_313_066
    print(f'{len(sizes)} scales, combined cardinality {sum(sizes):,}, largest {sizes[-1]:,}.')


if __name__ == '__main__':
    verify()
