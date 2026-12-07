from itertools import combinations
from functools import cache
from hashlib import sha256
import json


@cache
def extremal(up, down):
    """Classical split construction with no up-cup or down-cap."""
    if min(up, down) == 2:
        return 1
    return (extremal(up - 1, down), extremal(up, down - 1))


def size(tree):
    if isinstance(tree, int):
        return tree
    return sum(size(side) for side in tree)


def turn(tree, a, b, c):
    if isinstance(tree, int):
        return False
    left, right = tree
    cut = size(left)
    if c < cut:
        return turn(left, a, b, c)
    if a >= cut:
        return turn(right, a - cut, b - cut, c - cut)
    return b < cut


def audit(tree):
    labels = range(size(tree))
    signs = {t: turn(tree, *t) for t in combinations(labels, 3)}
    quads = list(combinations(labels, 4))
    fives = list(combinations(labels, 5))
    endpoints = {True: set(), False: set()}
    packets = [0] * 16
    for a, b, c, d in quads:
        v = [signs[t] for t in combinations((a, b, c, d), 3)]
        assert (v[0] == v[1] == v[2] or
                (v[0] == v[1] and v[2] == v[3]) or v[1] == v[2] == v[3])
        packets[sum(int(bit) << i for i, bit in enumerate(v))] += 1
        if v[0] == v[3]:
            endpoints[v[0]].add((a, d))
    for a, b, c, d, e in fives:
        assert not (signs[a, b, c] == signs[b, c, d] == signs[c, d, e])
    assert endpoints[False].isdisjoint(endpoints[True])
    bits = ''.join('1' if bit else '0' for bit in signs.values())
    return dict(labels=len(labels), triples=len(signs), quadruples=len(quads),
                quintuples=len(fives), packet_histogram=packets,
                positive_four_chain_endpoint_pairs=len(endpoints[True]),
                negative_four_chain_endpoint_pairs=len(endpoints[False]),
                lexicographic_triples_bit_sha256=sha256(bits.encode()).hexdigest(),
                tree=tree)


if __name__ == '__main__':
    print(json.dumps(audit((4, extremal(5, 4))), indent=2))
