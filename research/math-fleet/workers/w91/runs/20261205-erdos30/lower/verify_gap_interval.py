#!/usr/bin/env python3
"""Exact finite verification of the zero-crossing cut and its integer floor."""
from hashlib import sha256
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json


def sidon(marks, modulus=None):
    sums = [a+b for a,b in combinations_with_replacement(marks,2)]
    if modulus:
        sums = [z % modulus for z in sums]
    return len(set(sums)) == len(sums)


def main():
    masks = cuts = zero_crossings = sidon_cuts = ratio_cuts = 0
    for M in range(2,15):
        for k in range(2,M+1):
            for marks in combinations(range(M),k):
                residue = set(marks)
                is_sidon = sidon(marks,M)
                masks += 1
                for i, start in enumerate(marks):
                    nxt = marks[(i+1) % k]
                    G = (nxt-start) % M
                    assert G >= 1
                    empty = {(start+1+j) % M for j in range(G-1)}
                    assert empty.isdisjoint(residue) and len(empty) == G-1
                    lifted = sorted((z-nxt) % M+1 for z in marks)
                    assert len(set(lifted)) == k and lifted[0] == 1 and lifted[-1] == M-G+1
                    cuts += 1
                    zero_crossings += nxt < start
                    if is_sidon:
                        assert sidon(lifted)
                        sidon_cuts += 1
                        if 15001*M < 10000*k*G:
                            assert lifted[-1] <= M-15001*M//(10000*k)
                            ratio_cuts += 1
    for q in list(range(3,100001)) + [2**24, 10**12+39]:
        M = q*q-1
        assert (q-1)**2 <= M-15001*M//(10000*q)
    q = 2**24
    M = q*q-1
    data = dict(subsets=masks, oriented_cuts=cuts, zero_crossings=zero_crossings,
                integer_sidon_cuts=sidon_cuts, strict_ratio_sidon_cuts=ratio_cuts,
                bose_order_arithmetic_cases=100000, power_24=q, crop_sites=M-15001*M//(10000*q),
                square_predecessor_sites=(q-1)**2, source_sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(data,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
