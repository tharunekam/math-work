"""Compute exact mismatch distances for both masks from individual Rule 30 cells."""
from collections import Counter, deque
from pathlib import Path
import argparse
import json
import re

p = argparse.ArgumentParser()
p.add_argument('--verify', type=Path, required=True, help='W51DenseReset.lean')
args = p.parse_args()

def phase(i, wait):
    if i == 6:
        return 6 if wait else 7
    if i == 10:
        return 11 if wait else 13
    if i == 12:
        return 12 if wait else 13
    return 0 if i == 14 else i + 1

def black(i):
    return i < 7 or i == 13

def following(i, x, wait, z):
    old = [black(i)] + [(x >> j) & 1 for j in range(6)] + [z]
    new = [old[j-1] ^ (old[j] or old[j+1]) for j in range(1, 7)]
    return 64 * phase(i, wait) + sum(int(b) << j for j, b in enumerate(new))

successors = [[following(*divmod(u,64), w, z) for w in (False,True) for z in (False,True)] for u in range(960)]
back = [[] for _ in successors]
for u, neighbors in enumerate(successors):
    for v in neighbors:
        back[v].append(u)

def compute(mask):
    distances = [None] * 960
    q = deque()
    for u in range(960):
        i, x = divmod(u, 64)
        if (black(i) or x & 1) != ((mask >> i) & 1):
            distances[u] = 0
            q.append(u)
    while q:
        v = q.popleft()
        for u in back[v]:
            if distances[u] is None:
                distances[u] = distances[v] + 1
                q.append(u)
    for u, vs in enumerate(successors):
        prices = [distances[v] for v in vs if distances[v] is not None]
        i, x = divmod(u,64)
        mismatch = (black(i) or x & 1) != ((mask >> i) & 1)
        assert distances[u] == (0 if mismatch else 1 + min(prices) if prices else None)
    return distances

mode = [compute(0x3f7f), compute(0x607f)]
source = args.verify.read_text()
part = re.search(r'let table := if mode then 0x([a-f0-9]+) else 0x([a-f0-9]+)', source)
assert part
for k, table in [(1, part[1]), (0, part[2])]:
    mark = sum((v+1 if v is not None else 0) << (4*j) for j,v in enumerate(mode[k]))
    assert int(table,16) == mark
bad = {i:n for i,n in enumerate(mode[0][:64]) if n is not None}
assert bad == {5:8, 19:8, 28:7, 37:8, 44:7, 51:8, 60:7}
assert mode[0].count(None) == 493 and mode[1].count(None) == 0
assert max(x for x in mode[0] if x is not None) == 13 and max(mode[1]) == 10
print(json.dumps({'states':960, 'mask_state_pairs':1920, 'verified_transitions':7680,
    'minimum_mismatch_time_histograms':[dict(Counter('permanent' if x is None else str(x) for x in a)) for a in mode],
    'block_start':{'permanent_rows':57, 'earliest_mismatch_by_row':bad},
    'root_proved':False}, indent=2))
