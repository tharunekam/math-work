"""Audit augmenting-template output on stdin and the order-six integer fixture."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
import sys


SEED = (1, 1, 1, 1, -1, -1, -1, -1)
OLD = (0, 89512256, 295254439, 318344031, 57855753, 106810775, 197331068, 341113130)
OUTSIDE = (172748775, 171430638, 202845023)


def site_vector(name):
    a, b, c = map(int, name)
    return tuple((int(i == a) + int(i == b) - int(i == c)) * SEED[i] for i in range(8))


def maxima(deleted, sites):
    # Internal coordinates are stored after multiplying by the seed's signs.
    terms = [tuple(int(i == j) * SEED[i] for i in range(8)) for j in range(8)
             if j not in deleted]
    terms.extend(site_vector(name) for name in sites)
    first_new = 8 - len(deleted)
    rows = []
    for length in range(4):
        group = []
        for indices in combinations_with_replacement(range(len(terms)), length):
            mask = sum(1 << i for i in set(indices))
            coordinates = tuple(sum(terms[i][j] for i in indices) for j in range(8))
            group.append((mask, coordinates))
        rows.append(group)
    bounds = [0] * 6
    for left_size in range(4):
        for right_size in range(left_size, 4):
            outside = 6 - left_size - right_size
            if outside > 5:
                continue
            for left_mask, left in rows[left_size]:
                for right_mask, right in rows[right_size]:
                    if left_mask & right_mask or (left_mask | right_mask) < (1 << first_new):
                        continue
                    residual = sorted(a - b for a, b in zip(left, right))
                    norm = sum(residual[4:]) - sum(residual[:4]) + outside
                    assert norm % 2 == 0
                    bounds[outside] = max(bounds[outside], norm // 2)
    return tuple(bounds)


def check_fixture():
    assert sum(OLD[:4]) == sum(OLD[4:])
    word = ''.join('L' if i < 4 else 'R' for i in sorted(range(8), key=OLD.__getitem__))
    assert word == 'LRLRRLLR'
    names = ('014', '025', '125', '472', '473')
    added = []
    for name in names:
        a, b, c = map(int, name)
        assert OLD[a] < OLD[c] < OLD[b]
        added.append(OLD[a] + OLD[b] - OLD[c])
    assert added[1] + added[2] + added[4] == sum(OUTSIDE) == 547024436
    old = OLD + OUTSIDE
    kept = tuple(OLD[i] for i in range(8) if i not in (0, 1, 2, 3)) + OUTSIDE
    candidate = kept + tuple(added)
    assert len(set(candidate)) == 12 and min(old) <= min(candidate) <= max(candidate) <= max(old)
    assert all(x not in old for x in added)
    two = {sum(t) for t in combinations_with_replacement(old, 2)}
    three = {sum(t) for t in combinations_with_replacement(old, 3)}
    assert len(three) == 286 and all(2*x not in two and 3*x not in three for x in added)
    # Elimination of old mark 7 is an exact quotient by the primitive seed relation.
    canonical_by_sum = {}
    checked = 0
    for indices in combinations_with_replacement(range(len(old)), 5):
        counts = Counter(indices)
        canonical = tuple(counts[i] + counts[7]*SEED[i] for i in range(7))
        canonical += tuple(counts[i] for i in range(8, 11))
        total = sum(old[i] for i in indices)
        assert canonical_by_sum.setdefault(total, canonical) == canonical
        checked += 1
    assert checked == 3003


def main():
    seen = set()
    for line in sys.stdin:
        if not line.strip():
            continue
        word, delete, *sites, bound = line.split()
        assert word not in seen and len(sites) == 5 and bound == '2'
        seen.add(word)
        assert maxima(set(map(int, delete)), sites) == (6, 6, 6, 6, 5, 4)
    possible = set()
    for left in combinations(range(8), 4):
        word = ''.join('L' if i in left else 'R' for i in range(8))
        prefix = [2 * word[:k].count('L') - k for k in range(1, 8)]
        if left[0] == 0 and min(prefix) < 0 < max(prefix):
            possible.add(word)
    assert seen == possible and len(seen) == 21
    check_fixture()
    print("All 21 templates have maxima (6, 6, 6, 6, 5, 4).")
    print("All 3,003 five-term multisets matched the seed quotient in the integer example.")


if __name__ == '__main__':
    main()
