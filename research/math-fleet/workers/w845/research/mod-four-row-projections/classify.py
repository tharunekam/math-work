"""Exact row-projection classification over F2, with finite failure witnesses."""
import itertools
import json
from pathlib import Path

T = 10080
POSITIVE = [(2,3,5),(2,3,7),(2,5,7)]
NEGATIVE = [(2,3,4,6,8,9),(2,4,5,6,8,9),(2,4,6,7,8,9),(3,4,5,6,7,8,9)]
WEIGHTS = tuple(range(1,10))

def free_at(n, weights):
    return any(n % w == 0 for w in weights)

def parity_data():
    d = 1
    for w in WEIGHTS:
        d ^= d << w
    remainder = (1 << T) + 1
    while remainder.bit_length() >= d.bit_length():
        remainder ^= d << (remainder.bit_length() - d.bit_length())
    assert remainder == 0
    unsigned = [1] + [0] * T
    for w in WEIGHTS:
        for n in range(w,T+1):
            unsigned[n] = (unsigned[n] + unsigned[n-w]) % 4
    lags = [i for i in range(d.bit_length()) if (d >> i) & 1]
    odd = [c % 2 for c in unsigned]
    rows = [0] + [sum(1 << (n-i) for i in lags if n > i and odd[n-i])
                  for n in range(1,T+1)]
    affine = [sum(unsigned[n-i] // 2 for i in lags if n >= i) % 2 for n in range(T+1)]
    return odd, rows, affine

def examine(weights,rows,affine):
    basis = {}
    for n in range(1,T+1):
        if free_at(n,weights):
            continue
        value, combination = rows[n], 1 << n
        while value:
            pivot = value.bit_length()-1
            if pivot not in basis:
                basis[pivot] = value,combination
                break
            previous,older = basis[pivot]
            value ^= previous
            combination ^= older
        if not value:
            observed = [j for j in range(1,n+1) if combination >> j & 1]
            flip = 1 - (sum(affine[j] for j in observed) % 2)
            assert observed[-1] == n
            return dict(first_failure=n,earlier_rank=len(basis),dual_indices=observed,
                        first_row_minus_at=(n if flip else None))
    return dict(rank=len(basis))

def run():
    odd,rows,affine = parity_data()
    positive = {str(w):examine(w,rows,affine) for w in POSITIVE}
    negative = {str(w):examine(w,rows,affine) for w in NEGATIVE}
    assert all('rank' in v for v in positive.values())
    assert all('first_failure' in v for v in negative.values())
    good = bad = 0
    for k in range(10):
        for free in itertools.combinations(WEIGHTS,k):
            yes = 1 in free or any(set(w)<=set(free) for w in POSITIVE)
            no = any(set(free)<=set(w) for w in NEGATIVE)
            assert yes != no
            good += yes
            bad += no
    return dict(period=T,odd_sites=sum(odd[1:]),universal_masks=good,other_masks=bad,
                minimal_positive_avoiding_one=positive,maximal_negative=negative)

if __name__ == "__main__":
    print(json.dumps(run(),sort_keys=True,separators=(",",":")))
