"""Enumerate all size-neutral two-direction replacements on specified Q8 masks."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import argparse

from q7_axis_closure import LEFT, RIGHT, RI, maximum_independent


def edge(x, i):
    return 128*i+(x & ((1 << i)-1))+((x >> (i+1)) << i)


def drop(x,i):
    return (x & ((1 << i)-1))+((x >> (i+1)) << i)


FACES = [sum(1 << e for e in (edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)))
         for i,j in combinations(range(8),2) for x in range(256) if not x & (1<<i | 1<<j)]


@lru_cache(None)
def groups(i,j):
    masks = [[0]*64 for _ in range(4)]
    sites = {}
    for x in range(256):
        for ax in (i,j):
            if not x & (1<<ax):
                k = (x>>j)&1 if ax == i else 2+((x>>i)&1)
                u = drop(drop(x,j),i)
                e = edge(x,ax)
                masks[k][u] = e
                sites[e] = k,u
    left_index = {v:k for k,v in enumerate(LEFT)}
    constraints = [[[] for _ in LEFT] for _ in range(4)]
    mask = sum(1<<e for e in sites)
    for f in FACES:
        free = f & mask
        if free.bit_count() == 2:
            a = free & -free
            b = free ^ a
            k,u = sites[a.bit_length()-1]
            h,v = sites[b.bit_length()-1]
            assert k == h
            if u.bit_count() & 1:
                u,v = v,u
            constraints[k][left_index[u]].append((RI[v], f ^ free))
    return masks, constraints, mask


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('--new-masks',type=Path)
    args = parser.parse_args()
    graphs = [int(s,16) for s in args.input.read_text().split()]
    assert len(graphs) == len(set(graphs))
    seeds = set(graphs)
    outputs = set()
    profile = Counter()
    products = Counter()
    changed = 0
    for g in graphs:
        assert g.bit_count() == 682 and all(g & f != f for f in FACES)
        for i,j in combinations(range(8),2):
            bits, constraints, mask = groups(i,j)
            count = 0
            possibilities = []
            fixed = g & ~mask
            for physical, model in zip(bits,constraints):
                adj = [[v for v,sides in row if g & sides == sides] for row in model]
                optimum, choices = maximum_independent(adj,LEFT,RIGHT)
                count += optimum
                local = []
                for s in choices:
                    intervals = 0
                    for u,e in enumerate(physical):
                        if (s >> u) & 1:
                            intervals |= 1 << e
                    local.append((s, intervals))
                possibilities.append(local)
            assert fixed.bit_count() + count == 682, 'nonzero independent upper-bound surplus'
            tested = legal = 0
            for (sa,ma),(sb,mb),(sc,mc),(sd,md) in product(*possibilities):
                tested += 1
                if sa & sb & sc & sd:
                    continue
                h = fixed | ma | mb | mc | md
                legal += 1
                if h != g:
                    changed += 1
                    assert h.bit_count() == 682 and all(h & f != f for f in FACES)
                    outputs.add(h)
            assert legal > 0
            profile[legal] += 1
            products[tested] += 1
    new = sorted(outputs - seeds)
    if args.new_masks is not None:
        args.new_masks.write_text(''.join(f'{h:0256x}\n' for h in new))
    print('input labelled masks',len(seeds),'axis-pair cases',sum(profile.values()))
    print('independent products per pair',sorted(products.items()))
    print('legal neutral assignments per pair',sorted(profile.items()))
    print('changed labelled assignments',changed,'distinct changed targets',len(outputs),
          'outside input masks',len(new))


if __name__ == '__main__':
    main()
