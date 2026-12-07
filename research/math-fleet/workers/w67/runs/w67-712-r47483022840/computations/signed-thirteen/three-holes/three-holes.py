"""Independent integer replay for the H=3 endpoint of F13=161."""
from collections import Counter
from itertools import combinations, combinations_with_replacement
import json


def patterns():
    # Every regular vertex lies on at most one hole. The exceptional
    # vertices are labeled first and may have higher incidence.
    for special_masks, special_deficits in (
        [([mask], [2]) for mask in range(8)]
        + [(list(pair), [1, 1]) for pair in
           combinations_with_replacement(range(7), 2)]
    ):
        regular = []
        for hole in range(3):
            count = 3 - sum(mask >> hole & 1 for mask in special_masks)
            regular.extend([1 << hole] * count)
        regular.extend([0] * (13 - len(special_masks) - len(regular)))
        signatures = special_masks + regular
        deficits = special_deficits + [0] * len(regular)
        assert len(signatures) == len(deficits) == 13
        yield signatures, deficits


def check(signatures, deficits, cap_offset):
    vertices = range(13)
    degree = [mask.bit_count() for mask in signatures]
    assert sum(degree) == 9 and sum(deficits) == 2
    assert all(h <= 1 + s for h, s in zip(degree, deficits))
    holes = [frozenset(v for v in vertices if signatures[v] >> h & 1)
             for h in range(3)]
    assert all(len(hole) == 3 for hole in holes)
    q = [[None] * 13 for _ in vertices]
    upper = [[0] * 13 for _ in vertices]
    for i, j in combinations(vertices, 2):
        common = (signatures[i] & signatures[j]).bit_count()
        remaining = 3 - degree[i] - degree[j] + common
        cap = (92 if remaining == 0 else 93) - 87 + deficits[i] + deficits[j]
        upper[i][j] = upper[j][i] = cap
    for i in vertices:
        if deficits[i]:
            continue
        if sum(upper[i]) < 74:
            return 'regular_cap_sum'
        assert sum(upper[i]) == 74
        for j in vertices:
            if i != j:
                q[i][j] = q[j][i] = upper[i][j]
    special = [v for v in vertices if deficits[v]]
    if len(special) == 1:
        v = special[0]
        assert sum(q[v][j] for j in vertices if j != v) != 2 * (37 + deficits[v])
        return 'single_exception_sum'
    a, b = special
    value_a = 76 - sum(q[a][j] for j in vertices if j not in special)
    value_b = 76 - sum(q[b][j] for j in vertices if j not in special)
    if value_a != value_b:
        return 'exception_sums_differ'
    lower = -(signatures[a] & signatures[b]).bit_count()
    if not lower <= value_a <= upper[a][b]:
        return 'exception_pair_lower_bound'
    q[a][b] = q[b][a] = value_a
    assert all(sum(q[i][j] for j in vertices if j != i) == 2 * (37 + deficits[i])
               for i in vertices)
    for removed in combinations(vertices, 3):
        removed_set = frozenset(removed)
        remaining_holes = sum(not (removed_set & hole) for hole in holes)
        maximum_sign = -1 if removed_set in holes else 1
        lower_score = (161 - sum(37 + deficits[i] for i in removed)
                       + sum(q[i][j] for i, j in combinations(removed, 2))
                       - maximum_sign)
        cap = [67, 68, 68, 69][remaining_holes] + cap_offset
        if lower_score > cap:
            return 'three_deletion_cap'
    return 'survivor'


if __name__ == '__main__':
    exact = Counter(check(signatures, deficits, 0)
                    for signatures, deficits in patterns())
    control = Counter(check(signatures, deficits, 1)
                      for signatures, deficits in patterns())
    assert sum(exact.values()) == 36 and exact['survivor'] == 0
    assert control['survivor'] == 3
    print(json.dumps(dict(labelled_incidence_cases=36, exact=exact,
                          weakened_ten_caps_control=control), indent=2))
