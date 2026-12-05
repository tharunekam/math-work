"""Independently validate every emitted decreasing-root certificate by its literal edge colours."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import json
import lzma
from pathlib import Path

PAIRS = list(combinations(range(6), 2))
INDEX = {edge: i for i, edge in enumerate(PAIRS)}


def read_models(folder):
    rows = [line.split() for line in (folder/'models.tsv').read_text().splitlines()]
    return [tuple(map(int, row[3])) for row in rows], [int(row[2]) for row in rows], [row[1] == 'K' for row in rows]


def verify(folder, witness_file, order_file=None):
    models, sizes, kept = read_models(folder)
    excluded = {x['id'] for x in json.loads((folder/'reduced-obstructions-256.json').read_text())}
    rank = list(range(len(models)))
    if order_file is not None:
        ordering = [int(r) for r in order_file.read_text().splitlines()]
        eligible = {r for r,n in enumerate(sizes) if n==6 and r not in excluded}
        if len(ordering)!=len(eligible) or set(ordering)!=eligible:
            raise ValueError('rank order must contain each eligible six-site root exactly once')
        for i,r in enumerate(ordering):
            rank[r] = i
    remaining = defaultdict(set)
    seen = defaultdict(set)
    counts = Counter()
    with witness_file.open() as src:
        for line in src:
            r, x, flag, *rest = line.split()
            r, x = int(r), int(x)
            assert sizes[r] == 6 and r not in excluded and 0 <= x < 4096 and x not in seen[r]
            seen[r].add(x)
            counts[flag] += 1
            if flag == 'K':
                assert not rest
                remaining[r].add(x)
                continue
            assert flag in {'B','D'} and len(rest) == 2
            j, word = map(int,rest)
            assert 0 <= j < len(models) and sizes[j] == 6 and word % 65536 == j
            assert (flag == 'B' and j in excluded) or (flag == 'D' and rank[j] < rank[r] and j not in excluded)
            images = [(word >> (16+4*i)) & 15 for i in range(6)]
            colours = [(word >> (52+2*c)) & 3 for c in range(4)]
            assert len(set(images)) == 6 and max(images) < 7 and len(set(colours)) == 4
            for index,(u,v) in enumerate(PAIRS):
                i,k = sorted([images[u],images[v]])
                actual = (x >> (2*i)) & 3 if k == 6 else models[r][INDEX[i,k]]
                assert colours[models[j][index]] == actual
    compatible = total_pairs = 0
    source_singles = defaultdict(set)
    with lzma.open(folder/'reduced-sp.tsv.xz','rt') as src:
        for line in src:
            tag, root, *numbers = line.split()
            root = int(root)
            if tag == 'S':
                x, = map(int,numbers)
                assert x not in source_singles[root]
                source_singles[root].add(x)
            else:
                assert tag == 'P'
                x,y,c = map(int,numbers)
                total_pairs += 1
                if x in remaining[root] and y in remaining[root]: compatible += 1
    assert seen == source_singles
    survivor_counts = {r:len(xs) for r,xs in remaining.items() if xs}
    domain = sum(4*n*n for n in survivor_counts.values())
    print(f'{sum(counts.values())} input profiles checked, {counts["D"]} strict descents, {counts["B"]} explicit exclusions, {counts["K"]} unresolved')
    print(f'{len(survivor_counts)} six-site roots have an unresolved single; {domain} ordered coloured pair assignments; {compatible} retained among {total_pairs} recorded compatible edges')
    print('Each certificate explicitly matches all 15 edges and injects the sites and colours.')
    counts = Counter()
    positive_roots = set()
    with lzma.open(folder/'triangle-witnesses.xz','rt') as src:
        for line in src:
            r,x,y,z,xy,xz,yz,w = map(int,line.split())
            if all(a in remaining[r] for a in (x,y,z)):
                j = w % 65536
                counts[j] += 1
                if sizes[j] == 9 and kept[j]:
                    positive_roots.add(r)
    positive = {j:count for j,count in sorted(counts.items()) if sizes[j] == 9 and kept[j]}
    print(f'{sum(counts.values())} remaining triple outcomes; {sum(positive.values())} positive outcomes on {len(positive_roots)} distinct roots; nine-site entries {positive}')
    print('exit status 0')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('witnesses', type=Path)
    p.add_argument('--order', type=Path, help='total ordering of eligible six-site roots')
    a = p.parse_args()
    verify(Path(__file__).resolve().parent, a.witnesses, a.order)
