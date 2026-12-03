"""Exact exhaustive two-coordinate completions via four bipartite 16-vertex graphs."""
from itertools import combinations, product
from collections import Counter
from contextlib import redirect_stdout
from os import devnull
from pathlib import Path
import runpy

with open(devnull, 'w') as sink, redirect_stdout(sink):
    base = runpy.run_path(str(Path(__file__).with_name('verify.py')))
selected, layers, h = base['selected'], base['layers'], base['has_edge']
baseline = sum(map(len, selected))
base_edges = {(i, v) for i, vs in enumerate(selected) for v in vs}


def all_sets_near_max(d, f, bit):
    layer = [v for v in layers[d] if int(bool(v & (1 << f))) == bit]
    left = [v for v in layer if v.bit_count() % 2 == 0]
    right = set(layer) - set(left)
    adj = {v: {v ^ (1 << j) for j in range(6) if j not in (d, f) and h(v, j)
               and h(v ^ (1 << d), j)} for v in left}
    choices = []
    for bits in range(1 << len(left)):
        chosen = {v for t, v in enumerate(left) if bits & (1 << t)}
        allowed = right.difference(*(adj[v] for v in chosen))
        choices.append((chosen, allowed))
    maximum = max(len(a)+len(b) for a, b in choices)
    return maximum, choices


def expand(maximum, choices, slack):
    for chosen, allowed in choices:
        size = len(chosen) + len(allowed)
        for skip in range(slack - (maximum - size) + 1):
            for omitted in combinations(allowed, skip):
                yield chosen | (allowed - set(omitted))


def verify_pair(i, k):
    subproblems = [all_sets_near_max(d, f, bit) for d, f in [(i,k),(k,i)] for bit in (0,1)]
    old = len(selected[i]) + len(selected[k])
    slack = sum(maximum for maximum, _ in subproblems) - old
    fixed = base_edges - {(d,v) for d in (i,k) for v in selected[d]}
    mixed_bases = set(layers[i]) & set(layers[k])
    stats = Counter()
    best = None
    witness = None
    for is0, is1, ks0, ks1 in product(*(expand(m, choices, slack) for m, choices in subproblems)):
        mass = sum(map(len, (is0, is1, ks0, ks1)))
        if mass < old:
            continue
        if any(v in is0 and (v ^ (1 << k)) in is1 and v in ks0 and (v ^ (1 << i)) in ks1
               for v in mixed_bases):
            continue
        new = fixed | {(i,v) for v in is0|is1} | {(k,v) for v in ks0|ks1}
        degrees = Counter(x for d, v in new for x in (v, v ^ (1 << d)))
        defect = (sum((2 * degrees[v] - 6) ** 2 for v in range(64)) - 384) // 8
        stats[mass-old, defect] += 1
        score = (mass, -defect)
        if best is None or score > best:
            best, witness = score, new
    return slack, stats, witness


if __name__ == '__main__':
    for i, k in combinations(range(6), 2):
        slack, stats, witness = verify_pair(i, k)
        print((i, k), 'relaxation slack', slack, 'results', sorted(stats.items()), flush=True)
        if witness != base_edges:
            print('remove', sorted(base_edges-witness), 'add', sorted(witness-base_edges), flush=True)
