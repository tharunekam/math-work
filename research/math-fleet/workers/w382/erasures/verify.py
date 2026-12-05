"""Replay physical affine covers for all two- and three-site deletions of both extremizers."""
from collections import Counter
import gzip
import hashlib
from itertools import combinations
import json
from pathlib import Path
import sys

EXTREMA = (31804531573431, 32608170874599)
HALF = (1 << 45) - 1
BANK = ((4, 3), (12, 8), (18, 11), (24, 14))

def all_rows():
    rows = []
    for width, cap in BANK:
        for step in range(1, 89 // (width - 1) + 1):
            for start in range(90 - (width - 1) * step):
                points = [start + j * step for j in range(width)]
                left = sum(1 << i for i in points if i < 45)
                right = sum(1 << (i - 45) for i in points if i >= 45)
                if right:
                    rows.append((left, right, cap))
    return rows

def domain(population):
    selections = set()
    for m in EXTREMA:
        assert m.bit_count() == 24
        assert all(not (m & m >> d & m >> (2*d) & m >> (3*d)) for d in range(1, 15))
        sites = [1 << j for j in range(45) if m >> j & 1]
        selections.update(m - sum(t) for t in combinations(sites, 24-population))
    return sorted(selections)

def verify_tree(tree, mask, limit, rows):
    """Apply the original affine caps after accounting for fixed selected sites."""
    pending = [(tree, 0, 0)]
    leaves = nodes = 0
    while pending:
        item, yes, no = pending.pop()
        nodes += 1
        if item[0] == 's':
            _, j, on, off = item
            assert type(j) is int and 0 <= j < 45 and not (yes | no) >> j & 1
            pending.extend(((off, yes, no | (1 << j)), (on, yes | (1 << j), no)))
            continue
        kind, den, indices = item
        assert kind == 'l' and type(den) is int and den in (0, 1)
        union = allowance = 0
        for i in indices:
            assert type(i) is int and 0 <= i < len(rows)
            left, right, cap = rows[i]
            union |= right
            allowance += cap - (left & mask).bit_count() - (right & yes).bit_count()
        if den == 0:
            assert len(indices) == 1 and allowance < 0
        else:
            outside = HALF & ~(yes | no | union)
            assert yes.bit_count() + outside.bit_count() + allowance <= limit
        leaves += 1
    return nodes, leaves

def check(root, population):
    words = domain(population)
    source = root / f'trees-{population}.jsonl.gz'
    assignment = root / f'assignment{population}.json'
    with gzip.open(source, 'rt') as f:
        trees = [json.loads(s) for s in f]
    indices = json.loads(assignment.read_bytes())
    assert len(indices) == len(words) and set(indices) == set(range(len(trees)))
    masks = {m for m, _ in trees}
    assert len(masks) == len(trees) and masks <= set(words)
    rows = all_rows()
    counts = Counter()
    for m, i in zip(words, indices, strict=True):
        n, l = verify_tree(trees[i][1], m, 40 - population, rows)
        counts['replayed_nodes'] += n
        counts['replayed_leaves'] += l
    for m, tree in trees:
        n, l = verify_tree(tree, m, 40 - population, rows)
        counts['distinct_nodes'] += n
        counts['distinct_leaves'] += l
    return dict(prefix_population=population, suffix_limit=40-population,
                exact_profiles=len(words), source_trees=len(trees), physical_rows=len(rows), **counts,
                sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (source, assignment)},
                formal_replay='pending')

if __name__ == '__main__':
    root = Path(sys.argv[1])
    results = [check(root, k) for k in (21, 22)]
    (root / 'receipt.json').write_text(json.dumps(results, indent=2) + '\n')
    print(json.dumps(results), flush=True)
