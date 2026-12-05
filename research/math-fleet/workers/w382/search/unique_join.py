"""Reproduce a width-45 parity fiber over all 2^22 possible odd masks at once."""
import functools
from hashlib import sha256
import json

EVEN = 5999941
ODD = 689079
WIDTH = 22


@functools.cache
def column(n, j):
    if n == 0:
        return 0
    half = 1 << (n-1)
    if j == n-1:
        return ((1 << half)-1) << half
    previous = column(n-1, j)
    return previous | previous << half


def populations(columns):
    planes = []
    for c in columns:
        carry = c
        for k in range(len(planes)):
            x = planes[k]
            planes[k] = x ^ carry
            carry &= x
        planes.append(carry)
    return planes


def run():
    columns = [column(WIDTH, j) for j in range(WIDTH)]
    universe = (1 << (1 << WIDTH)) - 1
    selected = universe
    for j, p in enumerate(populations(columns)):
        selected &= p if 11 >> j & 1 else ~p
    weighted = selected.bit_count()
    for d in range(1, (WIDTH-1)//3+1):
        for a in range(WIDTH-3*d):
            selected &= ~(columns[a] & columns[a+d] & columns[a+2*d] & columns[a+3*d])
    pure = selected.bit_count()
    before = []
    for d in range(1, 15, 2):
        for a in range(45-3*d):
            pts = [a+j*d for j in range(4)]
            fs = [x//2 for x in pts if not x%2]
            os = [x//2 for x in pts if x%2]
            if all(EVEN >> x & 1 for x in fs):
                before.append(tuple(os))
                selected &= ~(columns[os[0]] & columns[os[1]])
    assert selected == 1 << ODD
    return {"fixed_even_mask": EVEN, "fixed_size": EVEN.bit_count(), "moving_width": WIDTH,
            "initial_options": 1 << WIDTH, "eleven_point_options": weighted,
            "progression_free_eleven_point_options": pure, "mixed_progressions_used": len(before),
            "distinct_conflict_edges": len(set(before)), "unique_odd_mask": ODD,
            "final_bitmap_sha256_little_endian": sha256(selected.to_bytes((1 << WIDTH)//8,'little')).hexdigest()}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
