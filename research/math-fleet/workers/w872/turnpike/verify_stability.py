"""Small exhaustive tests for the B3 difference reconstruction inequalities."""

from collections import Counter
from itertools import combinations, combinations_with_replacement


def is_b3(points):
    totals = [sum(triple) for triple in combinations_with_replacement(points, 3)]
    return len(set(totals)) == len(totals)


def differences(points):
    return {abs(x - y) for x, y in combinations(points, 2)}


def max_overlap(a, b):
    offsets = (Counter(y - sign * x for x in a for y in b) for sign in (1, -1))
    return max(max(counts.values()) for counts in offsets)


def check(a, b):
    allowed = differences(a)
    m = len(b)
    k = max_overlap(a, b)
    missing = sum(abs(x - y) not in allowed for x, y in combinations(b, 2))
    assert missing >= (m - k) * (k - 2), (a, b, k, missing)
    if k < m:
        assert missing >= m - 3
    if 8 * missing <= (m - 2) ** 2:
        defect = m - k
        assert 2 * defect <= m - 2
        assert (m - 2 - 2 * defect) ** 2 >= (m - 2) ** 2 - 4 * missing
    if len(a) == m and is_b3(b):
        # Exact Parseval evaluation by comparing autocorrelation coefficients.
        aa = Counter(x - y for x in a for y in a)
        bb = Counter(x - y for x in b for y in b)
        discrepancy = sum((aa[d] - bb[d]) ** 2 for d in aa.keys() | bb.keys())
        assert discrepancy == 4 * missing
    return k, missing


def main():
    labels = range(1, 10)
    checked = 0
    for size_a in range(1, 6):
        for suffix in combinations(labels, size_a - 1):
            a = (0, *suffix)
            if is_b3(a):
                for size_b in range(3, 11):
                    for tail in combinations(labels, size_b - 1):
                        check(a, (0, *tail))
                        checked += 1
    fixtures = 0
    for m in range(4, 19):
        a = tuple(4**j for j in range(m))
        for reflected in range(1, (m - 2) // 2 + 1):
            b = a[:-reflected] + tuple(a[0] + a[1] - t for t in a[-reflected:])
            assert is_b3(a) and is_b3(b)
            k, missing = check(a, b)
            assert k == m - reflected
            assert missing == (k - 2) * reflected
            fixtures += 1
    print(f"Exhaustive comparisons: {checked}")
    print(f"Equality examples with both sets B3: {fixtures}")


if __name__ == "__main__":
    main()
