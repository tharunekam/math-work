"""Classify the longest guaranteed raw residual interval modulo 3,129,357."""
import hashlib
import json
from math import isqrt
from verify import MODULUS as M, SHAPES, factor, norm_witness, powers_mod


def offset_sets():
    powers9, powers25 = powers_mod(9, M), powers_mod(25, M)
    return [{(u*x+v*y) % M for x in powers9 for y in powers25}
            for u,v,_ in SHAPES]


def bitset(values):
    packed = bytearray((M+7)//8)
    for i in values:
        packed[i//8] |= 1 << (i % 8)
    return int.from_bytes(packed, byteorder="little")


def rotate(bits, gap):
    k = gap % M
    return ((bits << k) & ((1 << M)-1)) | (bits >> (M-k))


def run():
    offsets = offset_sets()
    pure, mixed = bitset(offsets[0]), bitset(offsets[1] | offsets[2])
    remaining = (1 << M) - 1
    counts = []
    gap = 0
    while remaining:
        gap += 1
        if gap % 8 not in (2,5) or norm_witness(gap) is not None:
            continue
        failures = rotate(pure if gap % 8 == 5 else mixed, gap)
        removed = remaining & failures
        if removed:
            counts.append((gap, removed.bit_count()))
        next_remaining = remaining & ~failures
        if not next_remaining:
            winners = []
            while remaining:
                first = remaining & -remaining
                winners.append(first.bit_length()-1)
                remaining ^= first
        remaining = next_remaining
    assert sum(c for _,c in counts) == M
    assert winners == [1783397] and gap == 14818
    # Independent check for the extremal class. Work directly with offset residues,
    # without rotating bitsets. The certified gap is smaller than the modulus.
    c = winners[0]
    gaps = sorted({(c-s) % M for j,ss in enumerate(offsets) for s in ss
                   if ((c-s) % M) % 8 == (5 if j == 0 else 2) and (c-s)%M <= gap})
    bad = [t for t in gaps if any(p%4 == 3 and e%2 for p,e in factor(t))]
    assert bad == [gap]
    endpoint_b, endpoint_d = 80,108
    s = 9**endpoint_b + 4*25**endpoint_d
    assert (s+gap) % M == c and (s+gap) % 8 == 7
    assert factor(gap) == [[2,1],[31,1],[239,1]]
    example_b, example_d, x, y = 39,13,7,93
    n = 9**example_b + 4*25**example_d + x*x + y*y
    assert n%M == c and n%8 == 7 and x*x+y*y < gap
    return dict(modulus=M, total_classes=sum(c for _,c in counts),
                largest_first_failed_gap=gap, attaining_classes=winners,
                earliest_failure_distribution_sha256=hashlib.sha256(
                    json.dumps(counts,separators=(",",":")).encode()).hexdigest(),
                possible_distinct_gaps_through_threshold_in_winning_class=len(gaps),
                endpoint=dict(shape=[1,4],b=endpoint_b,d=endpoint_d,
                              gap=gap,factors=factor(gap),n=str(s+gap)),
                positive_example=dict(shape=[1,4],b=example_b,d=example_d,x=x,y=y,n=str(n)))


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
