"""Exact finite checks for the window identities and three critical-scale obstructions."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt


def compatible_blocks():
    blocks, used = [], set()
    for j in range(10):
        block = []
        for x in range(1 << j):
            new = {x - y for y in block}
            if not used.intersection(new):
                block.append(x)
                used.update(new)
                if len(block) == 2 + j:
                    break
        blocks.append(block)
    return blocks


def check_identities(blocks, q, h):
    gaps = [b - a for block in blocks for a, b in combinations(block, 2)]
    assert len(gaps) == len(set(gaps))
    diagonal = h * sum(map(len, blocks))

    def weight(length, residue=None):
        return sum(max(0, length - d) for d in gaps if residue is None or d % q == residue)

    squared_deviations = 0
    correlations = [0] * q
    for block in blocks:
        occupancy = {}
        for s in range(1 - 2*h, max(block) + 1):
            counts = Counter(x % q for x in block if s <= x < s + h)
            occupancy[s] = [counts[r] for r in range(q)]
        for s, counts in occupancy.items():
            total = sum(counts)
            squared_deviations += sum((q * value - total)**2 for value in counts)
            ahead = occupancy.get(s + h)
            if ahead is not None:
                for b in range(q):
                    correlations[b] += sum(counts[r] * ahead[(r+b) % q] for r in range(q))
    assert squared_deviations == q * (q-1) * diagonal + 2*q*q*weight(h,0) - 2*q*weight(h)
    assert correlations == [weight(2*h,b) - 2*weight(h,b) for b in range(q)]
    grid_weight = sum(max(0, h-d//q) for d in gaps if d % q == 0)
    lower = sum(Fraction(h*h*len(block)**2, (1 << j) + q*(h-1))
                for j, block in enumerate(blocks)) - diagonal
    assert lower <= 2*grid_weight <= h*(h-1)


def witness(n, numerator, denominator):
    # k_j is the least integer with denominator² * j * k_j² >= numerator² * 2^j.
    h = 1 << n
    guard = n.bit_length()
    low, high = n + guard, 2*n-guard
    lower = 0
    for j in range(low, high+1):
        a = numerator**2 * (1 << j)
        b = denominator**2 * j
        k = 1 + isqrt((a-1)//b)
        assert b*(k-1)**2 < a <= b*k*k
        windows = (1 << j) + h-1
        u,v = divmod(h*k,windows)
        lower += windows*u*(u-1)//2 + u*v
    budget = h*(h-1)//2
    assert lower > budget
    return low, high, 10000*(lower-budget)//budget


if __name__ == '__main__':
    blocks = compatible_blocks()
    for q in (1, 2, 3, 5, 7):
        for h in (1, 2, 5, 11, 24, 35):
            check_identities(blocks, q, h)
    print('30 exact residue/window replays over ten simultaneously compatible blocks.')
    for n, a, b in [(128, 3, 2), (512, 5, 4), (4096, 121, 100)]:
        lo, hi, excess = witness(n, a, b)
        print(f'Coefficient {a}/{b}, scales {lo}..{hi}, window 2^{n}: '
              f'required weighted pair count exceeds capacity by at least {excess} basis points.')
