"""Reconstruct three height-three ordinal words, decode them, and check every pair.

A word is a list of lists of lists of natural raw leaf increments. Its first
clock is the outer arity. A raw increment r emits at prev + r + 1. Trailing
empty blocks set the three arities to strictly increasing keys.
"""
import hashlib
import itertools
import json
from pathlib import Path

def realize(word):
    skeleton = [[], [], []]
    for clock, code in enumerate(word, 100):
        owner, height = divmod(int(code, 15), 5)
        tree = skeleton[owner]
        if height == 0:
            assert tree == []
            tree.append([[]])
        elif height == 3:
            assert tree
            tree.append([[]])
        elif height == 2:
            tree[-1].append([])
        else:
            assert height == 1
        tree[-1][-1].append(clock)
    largest = max(map(len, skeleton))
    for owner, tree in enumerate(skeleton):
        tree.extend([] for _ in range(largest + owner - len(tree)))
        prev = len(tree)
        for outer in tree:
            for inner in outer:
                for i, clock in enumerate(inner):
                    assert prev < clock
                    inner[i] = clock - prev - 1
                    prev = clock
    return skeleton

def decode(tree):
    prev = len(tree)
    emitted = []
    for i, outer in enumerate(tree):
        for j, inner in enumerate(outer):
            for k, gap in enumerate(inner):
                assert gap >= 0
                prev += 1 + gap
                emitted.append((prev, (i, j, k)))
    return emitted

def lca(p, q):
    return next(3 - i for i in range(3) if p[i] != q[i])

def check(profile, word):
    t = realize(word)
    assert len(t[0]) < len(t[1]) < len(t[2])
    labels = [decode(w) for w in t]
    seen = sorted(z for entries in labels for z, _ in entries)
    assert seen == list(range(100, 100 + len(word)))
    a, b, c, d = map(int, profile)
    for x, y in itertools.combinations(range(3), 2):
        order = sorted((z, i, path) for i in [x, y] for z, path in labels[i])
        runs = [(i, next(items)[2]) for i, items in itertools.groupby(order, key=lambda z: z[1])]
        assert [i for i, _ in runs] == [x, y]*6 + [x]
        for i, targets in [(x, [b, c, d, c, b]), (y, [a]*4)]:
            kept = [path for j, path in runs if j == i][1:]
            assert [lca(p, q) for p, q in zip(kept, kept[1:])] == targets

def main():
    path = Path(__file__).with_name('three_height_quotients.json')
    rows = json.loads(path.read_text())['certificates']
    expected = set(map(''.join, itertools.product('123', repeat=4)))
    assert len(rows) == len(expected) and {r[0] for r in rows} == expected
    for profile, word in rows:
        check(profile, word)
    sizes = [len(w) for _, w in rows]
    print(json.dumps(dict(checked_profiles=len(rows), physical_triangles=len(rows),
                          min_leaves=min(sizes), max_leaves=max(sizes),
                          certificates_sha256=hashlib.sha256(path.read_bytes()).hexdigest())))

if __name__ == '__main__':
    main()
