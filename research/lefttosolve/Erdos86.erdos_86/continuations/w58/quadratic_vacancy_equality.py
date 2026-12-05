"""Finite checks of the equality-case rank certificate and its sharp family."""
from itertools import combinations


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = row
                break
            row ^= pivots[pivot]
    return len(pivots)


def audit_certificates(n):
    pairs = list(combinations(range(n), 2))
    all_inputs = range(1 << n)
    signatures = [sum(1 << x for x in all_inputs if (x & mask).bit_count() % 2)
                  for mask in all_inputs]
    bits = (1 << (1 << n)) - 1
    compatible = 0
    for coefficients in range(1 << len(pairs)):
        matrix = [0] * n
        for k, (i, j) in enumerate(pairs):
            if coefficients >> k & 1:
                matrix[i] |= 1 << j
                matrix[j] |= 1 << i
        polar_rank = rank(matrix)
        for linear in all_inputs:  # A constant term preserves all gradients.
            tables = [signatures[row] ^ (bits if linear >> i & 1 else 0)
                      for i, row in enumerate(matrix)]
            eligible = sum(1 << i for i, row in enumerate(matrix) if row)
            bad = []
            for i, j in pairs:
                if not (matrix[i] >> j & 1) and tables[i] & tables[j]:
                    # A common true value gives a full square since both rows
                    # are independent of the two active directions.
                    bad.append((1 << i) | (1 << j))
            used = eligible
            while True:
                if not any(used & conflict == conflict for conflict in bad):
                    compatible += 1
                    for i in range(n):
                        if used >> i & 1:
                            missing = used & ~(matrix[i] | (1 << i))
                            assert missing.bit_count() <= 1
                            if missing:
                                j = missing.bit_length() - 1
                                assert tables[i] ^ tables[j] == bits
                    assert polar_rank >= (used.bit_count() + 1) // 2 - 1
                if not used:
                    break
                used = (used - 1) & eligible
    return (1 << (len(pairs) + n)), compatible


def sharp_example(t):
    n, a = 4*t, 2*t
    xbank = (1 << a) - 1
    ybank = ((1 << n) - 1) ^ xbank
    xs = range(1 << n)

    def value(x, axis):
        parity = [((x >> (2*k)) & 3).bit_count() % 2 for k in range(t)]
        if axis < a:
            return (sum(parity) - parity[axis // 2] + (axis % 2)) % 2
        weight = sum(parity)
        q = (weight*(weight-1)//2 + sum((x >> (2*k+1)) & 1 for k in range(t))) % 2
        return (q + (x & ybank & ~(1 << axis)).bit_count()) % 2

    rows = [list(map(lambda x: value(x, i), xs)) for i in range(n)]
    for axis, row in enumerate(rows):
        assert all(row[x] == row[x ^ (1 << axis)] for x in xs)
        assert 2*sum(row) == 1 << n
        matrix = [sum((row[0] ^ row[1 << i] ^ row[1 << j] ^
                       row[(1 << i) ^ (1 << j)]) << j for j in range(n))
                  for i in range(n)]
        assert rank(matrix) == (0 if axis < a else 2*(t//2))

    counts = [0]*5
    for i, j in combinations(range(n), 2):
        counts_pair = [0]*5
        for x in xs:
            if x & ((1 << i) | (1 << j)):
                continue
            occupancy = rows[i][x] + rows[j][x] + rows[i][x ^ (1 << j)] + rows[j][x ^ (1 << i)]
            counts_pair[occupancy] += 1
        k = 1 << (n-4)
        assert counts_pair == ([k, 0, k, 2*k, 0] if i < a <= j else [0, 0, 4*k, 0, 0])
        counts = [s + z for s, z in zip(counts, counts_pair)]
    return counts


if __name__ == "__main__":
    for dimension in range(2, 6):
        quadratics, feasible = audit_certificates(dimension)
        print(f"dimension {dimension}, {quadratics} quadratics up to constant, {feasible} compatible gradient subsets")
    for t in (2, 3):
        print(f"paired Q{4*t}, high polar rank {2*(t//2)}, face histogram {sharp_example(t)}")
