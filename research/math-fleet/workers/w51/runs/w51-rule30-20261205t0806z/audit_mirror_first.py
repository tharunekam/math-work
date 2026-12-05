"""Enumerate mirror first differences from the two edges and verify physical cells."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path


def first_age(distance):
    order = (distance & -distance).bit_length()-1
    return (1, 3, 4, 6, 7, 9, 15, 16)[order] if order < 8 else 18


width = 19
maximum = 8192
mask = (1 << width)-1
left = [1]
right = [1]
for _ in range(maximum + width):
    a, b = left[-1], right[-1]
    left.append(((a << 2) ^ ((a << 1) | a)) & mask)
    right.append((b ^ ((b << 1) | (b << 2))) & mask)
assert right[256] == right[0] and left[24] == left[20]
counts = Counter()
east_first_count = 0
comparisons = 0
for d in range(1, maximum+1):
    age = first_age(d)
    for r in range(age+1):
        agrees = ((left[d+r] ^ right[d+r]) & (1 << r)) == 0
        assert agrees == (r < age), (d, r)
        comparisons += 1
    east_black = d % 8 == 0 and d % 32 != 0
    assert ((right[d+age] >> age) & 1) == east_black, d
    assert ((left[d+age] >> age) & 1) == (not east_black), d
    east_first_count += east_black
    counts[age] += 1

direct_maximum = 512
sites = {0}
direct = 0
for t in range(direct_maximum+width):
    for r in range(width):
        d = t-r
        if 1 <= d <= direct_maximum and r <= first_age(d):
            assert ((-d in sites) == (d in sites)) == (r < first_age(d)), (d, r)
            if r == first_age(d):
                east_black = d % 8 == 0 and d % 32 != 0
                assert (d in sites) == east_black and (-d in sites) != east_black
            direct += 1
    sites = {i for i in range(-t-1, t+2)
             if ((i-1 in sites) != ((i in sites) or (i+1 in sites)))}

source = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30MirrorFirst.lean'
print(json.dumps({'source_sha256': sha256(source.read_bytes()).hexdigest(),
                  'distance_range': [1, maximum], 'edge_comparisons': comparisons,
                  'direct_distance_range': [1, direct_maximum],
                  'direct_spacetime_comparisons': direct, 'first_age_histogram': counts,
                  'east_black_first': east_first_count, 'west_black_first': maximum - east_first_count,
                  'lean_kernel_checked': False}, indent=2))
