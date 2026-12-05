"""Produce explicit path witnesses and every admissible labeled successor."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import hashlib
import json

ORDER = 20


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def all_paths(graph, start):
    """Shortest available simple 3- or 7-edge paths, grouped by endpoint."""
    paths = {}
    stack = [(start, 1 << start, (start,))]
    while stack:
        u, seen, path = stack.pop()
        if len(path) in (4, 8) and (u not in paths or len(path) < len(paths[u])):
            paths[u] = path
        if len(path) < 8:
            for v in bits(graph[u] & ~seen):
                stack.append((v, seen | (1 << v), path + (v,)))
    return paths


def packed(path):
    assert len(path) in (4, 8) and len(path) == len(set(path))
    return sum(v << (5*i) for i, v in enumerate(path)) + ((1 << 40) if len(path) == 8 else 0)


def extend(graph, i, added, fresh):
    g = list(graph) + [0] * fresh
    bad = None
    for j in added:
        if bad is None:
            bad = all_paths(g, i).get(j)
        g[i] |= 1 << j
        g[j] |= 1 << i
    for j in range(len(graph), len(g)):
        g[i] |= 1 << j
        g[j] |= 1 << i
    return tuple(g), bad


nodes = []
metrics = Counter()


def build(g):
    index = len(nodes)
    nodes.append(None)
    active = sum(1 << i for i, row in enumerate(g) if row.bit_count() < 4)
    assert active
    candidates = []
    for i in bits(active):
        paths = all_paths(g, i)
        k = len(g)
        legal = active & ~g[i] & ~(1 << i)
        blocked = {j: paths[j] for j in bits(legal) if j in paths}
        possible = legal & ~sum(1 << j for j in blocked)
        needed = 4-g[i].bit_count()
        slack = possible.bit_count() + ORDER-k - needed
        candidates.append((slack, i, legal, blocked, possible, needed))
        if slack < 0:
            break
    slack, i, legal, blocked, possible, needed = min(candidates, key=lambda x: x[:2])
    if slack < 0:
        # Only the shortest witnesses needed to prove a shortage are retained.
        minimum = legal.bit_count() + ORDER-len(g) - needed + 1
        assert minimum <= len(blocked)
        blocked = dict(sorted(blocked.items(), key=lambda x: (len(x[1]), x[0]))[:max(0,minimum)])
        possible = legal & ~sum(1 << j for j in blocked)
    table = []
    for size in range(max(0, len(g)+needed-ORDER), min(needed, possible.bit_count())+1):
        for added in combinations(bits(possible), size):
            child, bad = extend(g, i, added, needed-size)
            code = packed(bad)*2+1 if bad else build(child)*2
            table.append([g[i] | sum(1 << j for j in added), code])
            metrics['cycles' if bad else 'children'] += 1
    nodes[index] = [i, [packed(p) for p in blocked.values()], table]
    metrics['blockers'] += len(blocked)
    return index


if __name__ == '__main__':
    assert build((0,)) == 0
    out = Path(__file__).with_name('cover.json')
    data = json.dumps(nodes, separators=(',', ':')).encode()
    out.write_bytes(data)
    print(json.dumps({'rows':len(nodes),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),**metrics}))
