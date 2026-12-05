"""Exhaustively verify the pair design for all odd group orders through 51."""
from collections import Counter
from itertools import combinations


def edge(x, y):
    return tuple(sorted((x, y)))


def bose_blocks(s):
    for x in range(s):
        yield tuple((x, i) for i in range(3))
    half = (s + 1) // 2
    for x, y in combinations(range(s), 2):
        z = (half * (x + y)) % s
        for i in range(3):
            yield (x, i), (y, i), (z, (i + 1) % 3)


for s in range(1, 52, 2):
    blocks = list(bose_blocks(s))
    multiplicities = Counter(
        edge(a, b) for block in blocks for a, b in combinations(block, 2)
    )
    n = 3 * s
    assert len(blocks) == n * (n - 1) // 6
    assert len(multiplicities) == n * (n - 1) // 2
    assert set(multiplicities.values()) == {1}
    for k in range(n, n+6):
        assert n * (n - 1) >= k*k - 11*k

example = [2**i for i in range(15)]
blocks = bose_blocks(5)
used = set()
for block in blocks:
    x, y, z = sorted(example[3*a+i] for a, i in block)
    gaps = {y-x, z-y, z-x}
    assert len(gaps) == 3 and not (used & gaps)
    used |= gaps
assert len(used) == 15*14//2
print("26 complete pair designs verified, with 3 through 153 vertices.")
print("All 105 gaps of the 15-mark example divide into 35 disjoint Schur triples.")
