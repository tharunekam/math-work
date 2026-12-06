"""Exact finite replay for the mixed-radix Erdős 66 partial result (standard library)."""
from bisect import bisect_right
from collections import Counter
from math import isqrt


def sets_at(limit):
    low_mask = 0
    c, f = {0}, {0}
    spikes = []
    j = 0
    while (weight := 1 << (j * (j + 1))) <= limit:
        radix = 1 << (j + 1)
        low_mask |= (radix - 1) * weight
        c.add(weight)
        if radix * weight <= limit:
            f.add(radix * weight)
        if low_mask <= limit:
            spikes.append((low_mask, isqrt(weight * radix * radix)))
        j += 1
    x = {n for n in range(limit + 1) if n & ~low_mask in f}
    y = {n for n in range(limit + 1) if n & low_mask in c}
    overlap = {a + b for a in c for b in f if a + b <= limit}
    assert overlap == x & y
    return x, y, c, f, spikes


def exact_convolutions(sets, limit):
    # Every ordered-pair count is ≤limit+1. Packing coefficients in this base
    # turns integer multiplication into exact polynomial multiplication.
    width = ((limit + 1).bit_length() + 7) // 8
    def pack(values):
        blocks = bytearray(width * (limit + 1))
        for n in values:
            blocks[width * n] = 1
        return int.from_bytes(blocks, 'little')
    def read(product):
        blocks = product.to_bytes(width * (2 * limit + 2), 'little')
        return [int.from_bytes(blocks[i:i + width], 'little')
                for i in range(0, width * (limit + 1), width)]
    px, py, pi, ps = map(pack, sets)
    return tuple(read(z) for z in (px * py, px * px, py * py, pi * pi, ps * ps))


def verify(limit):
    x, y, c, f, spikes = sets_at(limit)
    mixed, xx, yy, ii, reps = exact_convolutions((x, y, x & y, x | y), limit)
    sparse_sums = sorted(a + b for a in c for b in f)
    assert all(m == bisect_right(sparse_sums, n) for n, m in enumerate(mixed))
    assert max(ii) <= 2040
    assert all(r >= 2 * m - overlap for r, m, overlap in zip(reps, mixed, ii))
    outside = [n for n in range(limit + 1) if xx[n] == yy[n] == 0]
    assert all(reps[n] == 2 * mixed[n] for n in outside)
    assert all(reps[n] >= bound for n, bound in spikes)
    # An independent elementary check of all five polynomial products on their
    # common low-order coefficients excludes a packing/byte-order convention error.
    for a, b, values in ((x, y, mixed), (x, x, xx), (y, y, yy),
                         (x & y, x & y, ii), (x | y, x | y, reps)):
        counts = Counter(i + j for i in a if i <= 128 for j in b if j <= 128 and i + j <= 128)
        assert all(values[n] == counts[n] for n in range(min(limit, 128) + 1))
    return {'largest_integer': limit, 'X_count': len(x), 'Y_count': len(y),
            'nonexceptional_count': len(outside), 'max_overlap_rep': max(ii),
            'spikes': [(n, bound, reps[n]) for n, bound in spikes]}


if __name__ == '__main__':
    import json
    print(json.dumps(verify(65536), indent=2))
