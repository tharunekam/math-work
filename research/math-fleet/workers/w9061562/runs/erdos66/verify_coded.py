"""Exact checks for the canonical large shifts and a small version of the same construction."""
from bisect import bisect_right
from itertools import combinations, combinations_with_replacement
import json

from verify_digital import exact_convolutions


def low_positions(last):
    positions = []
    j = 0
    while j * (j + 1) <= last:
        start = j * (j + 1)
        positions.extend(range(start, min(start + j + 1, last + 1)))
        j += 1
    return positions


def choose_shifts(start, stop, relative_code=False):
    # Increasing candidate masks makes the selection exactly the least admissible shift.
    low = low_positions(2 * stop)
    low_set = set(low)
    sums, centers, shifts = set(), [], []
    for k in range(start, stop + 1):
        binary = bin(k - start + 1 if relative_code else k)[2:]
        word = '0' * (len(binary) - 1) + binary
        positions = [p for p in low if p < k]
        assert len(positions) >= len(word)
        fixed = sum(1 << p for p, bit in zip(positions, word) if bit == '1')
        free = positions[len(word):]
        h = k if k in low_set else min(p for p in low if p > k)
        for subset in range(1 << len(free)):
            mask = fixed + sum(1 << free[i] for i in range(subset.bit_length()) if subset >> i & 1)
            center = (1 << h) + mask
            if center in centers:
                continue
            new_sums = {old + center for old in centers} | {2 * center}
            if new_sums.isdisjoint(sums):
                break
        else:
            raise AssertionError(f'No available Sidon extension at exponent {k}')
        sums.update(new_sums)
        centers.append(center)
        shifts.append((1 << k) + mask)
    assert len(sums) == len(centers) * (len(centers) + 1) // 2
    for a, b in combinations(shifts, 2):
        diff = b - a
        assert ((diff & -diff).bit_length() - 1) in low_set
    for a, i in zip(shifts, centers):
        assert all(b in low_set for b in range(i.bit_length()) if i >> b & 1)
        span = i - a
        assert all(b not in low_set for b in range(span.bit_length()) if span >> b & 1)
    return shifts, centers


def verify():
    canonical, centers = choose_shifts(128, 384)
    assert sum(1 for _ in combinations_with_replacement(centers, 2)) == 33153
    # The canonical first shift is >=2^128. A small genuinely nonempty convolution
    # exercise therefore uses the same prefix construction on relative indices.
    bound = (1 << 16) - 1
    shifts, centers = choose_shifts(9, 15, relative_code=True)
    mask = sum(1 << p for p in low_positions(15))
    d = {n for n in range(bound + 1) if n & ~mask == 0}
    e = {n for n in range(bound + 1) if n & mask == 0}
    layers = [{v + c for v in e if v + c <= bound} for c in shifts]
    y = set.union(*layers)
    assert len(y) == sum(map(len, layers))
    assert d & y == {i for i in centers if i <= bound}
    for layer, center in zip(layers, centers):
        assert d & layer == ({center} if center <= bound else set())
    mixed, dd, yy, ii, reps = exact_convolutions((d, y, d & y, d | y), bound)
    assert max(ii) <= 2
    assert all(m == bisect_right(shifts, n) for n, m in enumerate(mixed))
    assert all(r >= 2 * m - 2 for r, m in zip(reps, mixed))
    outside = [n for n in range(bound + 1) if dd[n] == yy[n] == 0]
    assert all(reps[n] == 2 * mixed[n] for n in outside)
    return {'canonical_first_exponent': 128, 'canonical_last_exponent': 384,
            'canonical_shifts': len(canonical), 'canonical_distinct_unordered_center_sums': 33153,
            'toy_first_exponent': 9, 'toy_last_exponent': 15, 'toy_prefix': bound,
            'toy_mixed_formulas_verified': len(reps), 'toy_nonexceptional_count': len(outside)}


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2))
