"""Exact finite B3, parity incidence, and sharp two-axis intersection checks."""
from itertools import combinations_with_replacement


def verify(dimension):
    endpoints = [10 ** i for i in range(2 * dimension)]
    gaps = [endpoints[i + 1] - endpoints[i] for i in range(0, len(endpoints), 2)]
    masks = range(2 ** dimension)
    sums = [sum(d for i, d in enumerate(gaps) if mask >> i & 1) for mask in masks]
    base = 6 * (1 + max(max(endpoints), max(sums))) + 1
    t, x0, x1 = base, base ** 2, base ** 3
    private = [base ** (4 + mask) for mask in masks]
    w = base ** (4 + len(sums))
    first = [w + x0, w + x1]
    rows = []
    pool = list(endpoints) + first
    for mask in masks:
        parity = mask.bit_count() % 2
        second = w + private[mask]
        third = w + t + sums[mask] - (x0, x1)[parity] - private[mask]
        row = (first[parity], second, third)
        assert sum(row) == 3 * w + t + sums[mask]
        rows.append(set(row))
        pool.extend((second, third))
    assert len(set(pool)) == len(pool)
    assert min(first + pool[len(endpoints) + 2:]) > max(endpoints)
    triple_sums = set()
    for triple in combinations_with_replacement(pool, 3):
        val = sum(triple)
        assert val not in triple_sums
        triple_sums.add(val)
    for i in masks:
        for j in range(i):
            distance = (i ^ j).bit_count()
            assert len(rows[i] & rows[j]) == int(distance % 2 == 0)
    print(f"dimension {dimension}: {len(sums)} cube entries, 2 first-color vertices, {len(pool)} total vertices, {len(triple_sums)} distinct three-term sums")


if __name__ == "__main__":
    for k in range(2, 6):
        verify(k)
