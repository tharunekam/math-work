"""Replay the four exact Paley residuals and a common positive rank-one cost profile."""
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import sys

ARCHIVE = Path(sys.argv[1]) if len(sys.argv) > 1 else (
    Path(__file__).resolve().parents[2] / 'endpoint_weight_trade_test.json')
OLD = [0, 1, 2, 3, 6, 7, 8, 10, 12, 13, 16]
RETAINED = [4, 5, 9, 11, 14, 15]
MATCH = [0, 1, 3, 7, 10, 6]
NEW = [2, 4, 5, 8, 9, 11, 12, 13, 14, 15, 16]
ROWS, COLS = [2, 0, 10], [4, 5, 10, 2]
U, V = [1, 1, 23], [1, 8, 46, 1]
F, G = [4, 2, 1], [7, 1, 1, 23]
COST = {11*e+w: U[i]+V[j]+F[i]*G[j]
        for i, e in enumerate(ROWS) for j, w in enumerate(COLS)}
SQUARES = {i*i % 17 for i in range(1, 17)}


def red(x, y):
    return int((x-y) % 17 in SQUARES)


def residual():
    assert set(OLD).isdisjoint(RETAINED) and set(NEW).isdisjoint(MATCH)
    assert set(OLD + RETAINED) == set(NEW + MATCH) == set(range(17))
    for i, j in combinations(range(6), 2):
        assert red(RETAINED[i], RETAINED[j]) == red(MATCH[i], MATCH[j])
    for vertices in combinations(range(17), 4):
        assert len({red(a, b) for a, b in combinations(vertices, 2)}) == 2
    vertices = ([('E', i) for i in ROWS] + [('W', j) for j in COLS]
                + [('R', i) for i in range(6)])
    clauses = set()
    for four in combinations(vertices, 4):
        es = [i for tag, i in four if tag == 'E']
        ws = [j for tag, j in four if tag == 'W']
        if not es or not ws:
            continue
        colors = set()
        for (side, i), (other, j) in combinations(four, 2):
            if side == 'E' and other == 'W':
                continue
            labels = {'E': OLD, 'W': NEW, 'R': MATCH if side == 'W' else RETAINED}
            colors.add(red(labels[side][i], labels[other][j]))
        if len(colors) == 1:
            clauses.add((colors.pop(), frozenset(11*e+w for e in es for w in ws)))
    return clauses


def peeled(clauses):
    live = {(c, e) for c, e in clauses if not any(d == c and f < e for d, f in clauses)}
    while True:
        per_color = [set().union(*(e for c, e in live if c == k)) for k in (0, 1)]
        common = per_color[0] & per_color[1]
        next_live = {(c, e) for c, e in live if e <= common}
        if next_live == live:
            return live
        live = next_live


def audit(clauses, orientation):
    required = [e for c, e in clauses if c == orientation]
    forbidden = [e for c, e in clauses if c != orientation]
    assert all(len(e & f) <= 1 for e in required for f in forbidden)
    pairs = sorted(set.union(set(), *required, *forbidden))
    hit, minimal = [], []
    for size in range(len(pairs)+1):
        for subset in combinations(pairs, size):
            chosen = set(subset)
            if not all(chosen & e for e in required):
                continue
            item = (sum(COST[p] for p in subset), subset)
            hit.append(item)
            if all(any(chosen & e == {p} for e in required) for p in subset):
                minimal.append((item, not any(e <= chosen for e in forbidden)))
    good = [item for item, ok in minimal if ok]
    (best,) = good
    assert sorted(hit)[0] == best and sorted(hit)[1][0] > best[0]
    bad_costs = Counter(item[0] for item, ok in minimal if not ok)
    assert sum(bad_costs.values()) == 15
    return {'pair_count': len(pairs), 'subsets_checked': 2**len(pairs),
            'red_hitters': len(hit), 'good_minimal': len(good), 'bad_minimal': 15,
            'unique_minimum': list(best[1]), 'cost': best[0],
            'runner_up_all_red_hitters': sorted(hit)[1][0],
            'minimum_bad_minimal_cost': min(bad_costs),
            'bad_minimal_cost_histogram': sorted(bad_costs.items())}


def main():
    data = ARCHIVE.read_bytes()
    archived = json.loads(data)['example']
    assert archived['es'] == ROWS and archived['ws'] == COLS
    raw = residual()
    core = peeled(raw)
    for key, expected in [('raw', raw), ('a', core)]:
        actual = [(r['c'], frozenset(r['k'])) for r in archived[key]]
        assert len(actual) == len(expected) and set(actual) == expected
    assert (len(raw), len(core)) == (24, 10)
    out = {'archive_sha256': sha256(data).hexdigest(), 'rows': ROWS, 'columns': COLS,
           'u': U, 'v': V, 'f': F, 'g': G,
           'cost_matrix': [[COST[11*e+w] for w in COLS] for e in ROWS],
           'orientations': {f'{name}_{c}': audit(clauses, c)
                            for name, clauses in [('raw', raw), ('core', core)]
                            for c in (0, 1)}}
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
