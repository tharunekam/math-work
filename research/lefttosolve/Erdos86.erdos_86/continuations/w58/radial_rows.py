"""Exact finite checks for cube edges depending on distance to a row center."""

from itertools import combinations
from math import comb


def weight(m, h):
    return comb(m, h) if 0 <= h <= m else 0


def joint_count(m, r, h, k):
    # Off-center bits contribute opposite distances; the others agree.
    if (h + k - r) % 2:
        return 0
    return weight(m - r, (h + k - r) // 2) * weight(r, (h - k + r) // 2)


def replay_joint_counts():
    checks = 0
    for m in range(10):
        for r in range(m + 1):
            observed = [[0] * (m + 1) for _ in range(m + 1)]
            second_center = (1 << r) - 1
            for x in range(1 << m):
                observed[x.bit_count()][(x ^ second_center).bit_count()] += 1
            for h in range(m + 1):
                for k in range(m + 1):
                    assert observed[h][k] == joint_count(m, r, h, k)
                    checks += 1
    return checks


def replay_parity():
    checks = 0
    for m in range(1, 10):
        weights = [comb(m, h) for h in range(m + 1)]
        for mask in range(1 << (m + 2)):
            g = [(mask >> h) & 1 for h in range(m + 2)]
            pair = [g[h] + g[h + 1] for h in range(m + 1)]
            total = sum(a * b for a, b in zip(weights, pair))
            for parity in range(2):
                same = range(parity, m + 1, 2)
                signed = 2 * sum(weights[h] * pair[h] for h in same) - total
                adjacent = 2 * sum(weights[h] * g[h] * g[h + 1] for h in same)
                assert abs(signed) <= 2 * max(weights)
                assert adjacent >= total - (1 << m) - 2 * max(weights)
                checks += 1
    return checks


def radial_options(n):
    """The weight and the faces on which the row has both parallel edges."""
    faces = []
    for i, j in combinations(range(n), 2):
        for x in range(1 << n):
            if x & ((1 << i) | (1 << j)) == 0:
                faces.append((i, j, x))
    options = []
    for i in range(n):
        site_vertices = [x for x in range(1 << n) if x & (1 << i) == 0]
        transverse = [(index, other, x) for index, (a, b, x) in enumerate(faces)
                      for row, other in ((a, b), (b, a)) if row == i]
        best = {}
        # A single translation of the whole cube sets the first center to zero.
        for center in ([0] if i == 0 else site_vertices):
            levels = [(x ^ center).bit_count() for x in site_vertices]
            for mask in range(1 << n):
                present = [bool(mask & (1 << h)) for h in range(n)]
                count = sum(present[h] for h in levels)
                # An alternating row of size half has no face restrictions.
                if count < len(site_vertices) // 2:
                    continue
                forbidden = 0
                for index, other, x in transverse:
                    h = (x ^ center).bit_count()
                    k = (x ^ center ^ (1 << other)).bit_count()
                    if present[h] and present[k]:
                        forbidden |= 1 << index
                if forbidden not in best or count > best[forbidden][0]:
                    best[forbidden] = count, center, mask
        raw = sorted([(count, forbidden, center, mask)
                      for forbidden, (count, center, mask) in best.items()],
                     key=lambda opt: (-opt[0], opt[1].bit_count(), opt[1]))
        clean = []
        for option in raw:
            _, forbidden, _, _ = option
            if all(old[1] & forbidden != old[1] for old in clean):
                clean.append(option)
        options.append(clean)
    return options


def optimum(n):
    choices = radial_options(n)
    best = -1
    witness = None
    def enumerate_rows(remaining, score, selected):
        nonlocal best, witness
        if not remaining:
            if score > best:
                best, witness = score, tuple(selected)
            return
        if score + sum(row[0][0] for row in remaining) <= best:
            return
        for count, forbidden, center, mask in remaining[0]:
            compatible = [[opt for opt in row if not opt[1] & forbidden]
                          for row in remaining[1:]]
            # A half-density alternating row is available at every level.
            if all(compatible):
                enumerate_rows(compatible, score + count, selected + [(center, mask)])
    enumerate_rows(choices, 0, [])
    # Reconstruct the literal edges of the best graph independently.
    graph = set()
    for i, (center, mask) in enumerate(witness):
        for x in range(1 << n):
            if x & (1 << i) == 0 and mask & (1 << (x ^ center).bit_count()):
                graph.add((x, i))
    assert len(graph) == best
    for i, j in combinations(range(n), 2):
        for x in range(1 << n):
            if x & ((1 << i) | (1 << j)) == 0:
                assert not {(x, i), (x, j), (x ^ (1 << j), i), (x ^ (1 << i), j)} <= graph
    return best, witness


if __name__ == "__main__":
    print("joint distance counts", replay_joint_counts())
    print("parity estimates", replay_parity())
    for n in range(2, 7):
        maximum, witness = optimum(n)
        print(f"Q{n} radial maximum {maximum}; witnesses (center, weight mask) {witness}")
