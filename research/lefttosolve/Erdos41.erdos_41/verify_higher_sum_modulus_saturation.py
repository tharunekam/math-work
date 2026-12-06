"""Check the exact modular cancellation identity and primitive counting bounds."""

from collections import Counter
from itertools import combinations_with_replacement
from math import comb, factorial


def greedy_sites(h, n):
    row = [0]
    candidate = 1
    while len(row) < n:
        values = [sum(c) for c in combinations_with_replacement(row + [candidate], h)]
        if len(values) == len(set(values)):
            row.append(candidate)
        candidate += 1
    return row


def run_row(h, A, moduli):
    n, diameter = len(A), A[-1] - A[0]
    primitive = {}
    checks = 0
    for k in range(1, h + 1):
        sums = []
        for a in combinations_with_replacement(range(n), k):
            mask = sum(1 << i for i in set(a))
            sums.append((sum(A[i] for i in a), mask))
        sums.sort()
        assert all(x[0] != y[0] for x, y in zip(sums, sums[1:]))
        primitive_d = Counter()
        for i, (higher, high_mask) in enumerate(sums):
            for lower, low_mask in sums[:i]:
                if not low_mask & high_mask:
                    primitive_d[higher - lower] += 1
        primitive[k] = {M: sum(m for d, m in primitive_d.items() if d % M == 0) for M in moduli}
        for M in moduli:
            fibres = Counter(s % M for s, _ in sums)
            collisions = sum(v * (v - 1) // 2 for v in fibres.values())
            predicted = sum(comb(n + k - r - 1, k - r) * primitive[r][M]
                            for r in range(1, k + 1))
            assert collisions == predicted
            for ell in range(1, h // k + 1):
                t = k * ell
                bound = 2**(2*t) * factorial(t)**2 * n**max(0, 2*t-h) * (t*diameter // M)
                assert primitive[k][M]**ell <= bound
            if h == 3 and k == 2:
                assert collisions <= n * (2 * diameter // M)
            checks += 1
    return checks


if __name__ == "__main__":
    moduli = list(range(1, 65)) + [97, 121, 169, 257, 4096]
    checks = 0
    for h in range(2, 8):
        n = 6 if h <= 5 else 5
        rows = [greedy_sites(h, n), [(h + 1)**j for j in range(n)]]
        for row in rows:
            checks += run_row(h, row, moduli)
    for h in range(2, 101):
        for k in range(1, h+1):
            condition = all(any(h-k <= r*j <= k for j in range(1, k+1)) for r in range(1, k+1))
            assert condition == (k >= 2*h//3)
    print(f"12 ordinary Bh rows; {checks} exact modulus/order expansions; "
          "5049 arithmetic threshold checks; all primitive moment bounds passed")
