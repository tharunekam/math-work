#!/usr/bin/env python3
"""Independent exhaustive binary parity-block census; no Gaussian norm computation."""
import json
from collections import Counter

def census(L):
    mask = (1 << L) - 1
    A = [x for x in range(1 << L) if x.bit_count() % 2 == 0]
    B = [x for x in range(1 << L) if x.bit_count() % 2 == 1]
    one, other, both = set(), set(), set()
    signatures = Counter()
    for x in A:
        for y in B:
            one.add(x | y)
            other.add((mask ^ x) | (mask ^ y))
            both.add((x | y, (mask ^ x) | (mask ^ y)))
            signatures[(x & (mask ^ y), y & (mask ^ x))] += 1
    assert one == other == set(range(1, 1 << L))
    assert len(both) == (3**L - 1)//2
    assert max(signatures.values()) == 2**(L-2)
    assert len(A) == len(B) == 2**(L-1)
    return dict(L=L, ordered_pairs=len(A)*len(B), projected_one=len(one), projected_both=len(both), max_signed_signature=max(signatures.values()), types_per_color=len(A))

if __name__ == '__main__':
    result = [census(L) for L in range(2, 11)]
    assert 3**5 < 2**8
    print(json.dumps(result, indent=2))
