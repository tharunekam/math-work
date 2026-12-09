"""Independent direct square census and optimal-star verification for the Q23 witness."""
from collections import Counter
from itertools import combinations

rows = [(0, 3, 4, 5), (1, 3, 6, 7), (2, 4, 6, 8),
        (3, 2), (4, 1), (5, 8), (6, 0), (7, 2), (8,)]
g = len(rows)
axes = [(i, a) for i, row in enumerate(rows) for a in range(len(row))]
n = len(axes)
assert all(row[0] == i for i, row in enumerate(rows))
coeff = [[0] * g for _ in rows]
for i, j in combinations(range(g), 2):
    common = set(rows[i]) & set(rows[j])
    assert len(common) <= 1
    if common:
        symbol, = common
        coeff[i][j], coeff[j][i] = rows[i].index(symbol), rows[j].index(symbol)
    else:
        coeff[i][j], coeff[j][i] = int(len(rows[i]) > 1), int(len(rows[j]) > 1)
    assert coeff[i][j] != 0 or coeff[j][i] != 0
active = []
for state in range(1 << g):
    mask = set()
    for i in range(g):
        label = 0
        for j in range(g):
            if state >> j & 1:
                label ^= coeff[i][j]
        mask.add(axes.index((i, label)))
    active.append(mask)

histogram = Counter()
for state, star in enumerate(active):
    assert len(star) == g
    # Build conflicts and count original faces directly from four original edge tests.
    conflicts = set()
    for a, b in combinations(range(n), 2):
        i, j = axes[a][0], axes[b][0]
        across_a = active[state ^ (1 << i)]
        across_b = active[state ^ (1 << j)]
        assert (a in star) == (a in across_a) and (b in star) == (b in across_b)
        inside = int(a in star) + int(b in star)
        outer_a, outer_b = a in across_b, b in across_a
        if outer_a and outer_b:
            conflicts.add((a,b))
        count = inside + outer_a + outer_b
        assert count < 4
        opposite = (a in star and outer_a) or (b in star and outer_b)
        pattern = ['empty', 'single', 'opposite' if opposite else 'adjacent', 'triple'][count]
        histogram[pattern] += 1

    # Translate the cover using the actual selected direction of each group.
    labels = dict(axes[a] for a in star)
    blocks = [[] for _ in rows]
    for a, (i, label) in enumerate(axes):
        blocks[rows[i][labels[i] ^ label]].append(a)
    for block in blocks:
        assert len(star.intersection(block)) == 1
        assert all(pair in conflicts for pair in combinations(block,2))
    assert sorted(a for block in blocks for a in block) == list(range(n))

# Each parity state comes from 2^(n-g) actual vertices. Every face has four vertices.
face_counts = {kind: count * 2**(n-g) // 4 for kind, count in histogram.items()}
assert sum(face_counts.values()) == n*(n-1)//2 * 2**(n-2)
assert face_counts['empty']-face_counts['opposite'] == 2**21
print(f'Q{n}, {1<<g} parity states, {1<<(n-g)} cube vertices per state, regular degree {g}')
print('nine-clique partition verified at every state')
print('face counts', dict(sorted(face_counts.items())))
print('D', face_counts['empty']-face_counts['opposite'])
