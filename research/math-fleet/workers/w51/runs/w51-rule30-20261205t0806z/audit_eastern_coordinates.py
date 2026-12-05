"""Replay the joint first-arrival records using packed and direct singleton rows."""
from hashlib import sha256
import json
from pathlib import Path


def check_windows(code, k, starts):
    period = 1 << k
    mask = period - 1
    complete = set(range(period))
    tests = 0
    for start in starts:
        window = [word & mask for word in code[start:start + period]]
        assert len(window) == period and set(window) == complete, (start, k)
        tests += len(window)
    return tests


width = 56
bits = (1 << width) - 1
levels = 13
period = 1 << levels
horizon = 2 * period + width
right = [1]
for t in range(horizon):
    row = right[-1]
    right.append((row ^ ((row << 1) | (row << 2))) & bits)

ages = []
for k in range(levels):
    change = right[0] ^ right[1 << k]
    assert change != 0, k
    age = (change & -change).bit_length() - 1
    assert age < width and (not ages or ages[-1] < age), (k, age)
    ages.append(age)

coordinates = [
    sum(((right[d+r] >> r) & 1) << k for k, r in enumerate(ages))
    for d in range(2 * period)
]
windows = 0
for k in range(levels+1):
    length = 1 << k
    starts = sorted({0, 1, length//2, length-1, 2*length//3, period-1, period})
    windows += check_windows(coordinates, k, starts)
    mask = length - 1
    for i in range(len(coordinates)-length):
        assert (coordinates[i] & mask) == (coordinates[i+length] & mask)

# Independent physical updates, reading each site at global time d + age.
direct_limit = 512
direct_horizon = direct_limit + max(ages)
physical = []
row = {0}
for t in range(direct_horizon+1):
    physical.append(row)
    row = {x for x in range(-t-1, t+2)
           if ((x-1 in row) != ((x in row) or (x+1 in row)))}
direct = 0
for d in range(direct_limit+1):
    for k, age in enumerate(ages):
        assert ((coordinates[d] >> k) & 1) == (d in physical[d+age])
        direct += 1

source = Path(__file__).resolve().parent.parent / 'w51-rule30-20261205t0202z' / 'lean' / 'Rule30EasternCoordinates.lean'
print(json.dumps({
    'source_sha256': sha256(source.read_bytes()).hexdigest(),
    'sample_ages': ages,
    'sites': len(coordinates),
    'largest_window': period,
    'window_records_checked': windows,
    'coordinate_period_comparisons': sum(len(coordinates) - (1 << k) for k in range(levels+1)),
    'independent_physical_readings': direct,
    'kernel_checked': False,
}, indent=2))
