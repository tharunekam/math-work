"""Whole-template transfers of the released square-free 304-edge Q7 classes.

Reading and writing use the same conventions as q7_axis_closure.py. Each run
starts with the entire original catalogue and tests one family. The masks in
--new-masks are the new classes reachable by repeated use of that family.
"""
from collections import Counter, deque
from dataclasses import dataclass
from itertools import combinations, permutations
from pathlib import Path
import argparse
import gzip
import json

from q7_axis_closure import FACES, N, canonical, indices, maximum_independent

FAMILIES = {'corner':(2,0x2), 'selector':(3,0x2e),
            'majority':(3,0x8e), 'four':(4,0x1bd8)}


@dataclass
class Template:
    mask: int
    left: tuple
    right: tuple
    constraints: list


def prepare(mask, faces=FACES):
    pairs = []
    neighbors = {e:[] for e in indices(mask)}
    for face in faces:
        touched = face & mask
        if touched:
            u,v = indices(touched)
            neighbors[u].append(v)
            neighbors[v].append(u)
            pairs.append((u,v,face ^ touched))
    color = {}
    for e in neighbors:
        if e not in color:
            color[e] = 0
            stack = [e]
            while stack:
                u = stack.pop()
                for v in neighbors[u]:
                    if v in color:
                        assert color[u] != color[v]
                    else:
                        color[v] = color[u] ^ 1
                        stack.append(v)
    left = tuple(e for e in neighbors if not color[e])
    right = tuple(e for e in neighbors if color[e])
    li = {v:k for k,v in enumerate(left)}
    ri = {v:k for k,v in enumerate(right)}
    conditional = [[] for _ in left]
    for u,v,fixed in pairs:
        if color[u]:
            u,v = v,u
        conditional[li[u]].append((ri[v],fixed))
    return Template(mask,left,right,conditional)


def template_masks(d, truth, dimension):
    orderings = set()
    for p in permutations(range(d)):
        image = [sum(((v >> j) & 1) << k for k,j in enumerate(p)) for v in range(1 << d)]
        for t in range(1 << d):
            s = sum(((truth >> (image[v] ^ t)) & 1) << v for v in range(1 << d))
            # Complementing a Boolean function leaves its boundary unchanged.
            orderings.add(min(s,s ^ ((1 << (1 << d)) - 1)))
    for axes in combinations(range(dimension),d):
        image = [sum(((v >> j) & 1) << k for k,j in enumerate(axes)) for v in range(1 << dimension)]
        for table in sorted(orderings):
            mask = sum(1 << ((1 << (dimension - 1))*j + (v & ((1 << j)-1)) + ((v >> (j+1)) << j))
                       for k,j in enumerate(axes) for v in range(1 << dimension)
                       if not (v & (1 << j)) and
                       (((table >> image[v]) ^ (table >> (image[v] ^ (1 << k)))) & 1))
            yield mask


def all_templates(name):
    masks = list(template_masks(*FAMILIES[name], N))
    assert len(masks) == len(set(masks))
    return [prepare(mask) for mask in sorted(masks)]


def write_table(path, lines):
    data = ''.join(lines).encode()
    path.write_bytes(gzip.compress(data,mtime=0) if path.suffix == '.gz' else data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue',type=Path)
    parser.add_argument('family',choices=FAMILIES)
    parser.add_argument('--new-masks',type=Path)
    parser.add_argument('--transitions',type=Path,
                        help='source number, target canonical mask, count of changed moves')
    parser.add_argument('--seeds-only',action='store_true')
    args = parser.parse_args()
    seeds = [int(f'{int(s,16):0448b}'[::-1],2)
             for s in json.loads(args.catalogue.read_text())['canonical']]
    assert len(seeds) == len(set(seeds)) == 180
    assert all(g.bit_count() == 304 and all(0 < (g & f) < f for f in FACES) for g in seeds)
    memo = {g:canonical(g) for g in seeds}
    known = set(memo.values())
    assert len(known) == 180
    seed_keys = known.copy()
    todo = deque(seeds)
    templates = all_templates(args.family)
    print(f'{args.family} templates={len(templates)} free edges={templates[0].mask.bit_count()} '
          f'initial orbits={len(known)}',flush=True)
    histogram = Counter()
    unchanged = alternatives = tested = empty_solutions = 0
    new = set()
    empty_classes = set()
    transitions = Counter()
    least = None
    while todo:
        g = todo.popleft()
        tested += 1
        for template in templates:
            adj = [[v for v,required in row if g & required == required]
                   for row in template.constraints]
            optimum, solutions = maximum_independent(adj,template.left,template.right)
            fixed = g & ~template.mask
            old = g & template.mask
            if optimum != old.bit_count():
                z = fixed | next(solutions)
                assert all(z & f != f for f in FACES)
                raise RuntimeError(f'{z.bit_count()} edges attainable: {z:0112x}; '
                                   'strictly improvable source found')
            count = 0
            present_old = False
            for moving in solutions:
                count += 1
                if moving == old:
                    assert not present_old
                    present_old = True
                    unchanged += 1
                    continue
                alternatives += 1
                h = fixed | moving
                assert h.bit_count() == 304 and all(h & f != f for f in FACES)
                k = memo.get(h)
                if k is None:
                    k = canonical(h)
                    memo[h] = k
                transitions[tested-1,k] += 1
                if k not in seed_keys:
                    candidate = ((h ^ g).bit_count(),tested-1,g,template.mask,h,k)
                    if least is None or candidate < least:
                        least = candidate
                if any(not (h & f) for f in FACES):
                    empty_solutions += 1
                    if k not in empty_classes:
                        if len(empty_classes) < 2:
                            print(f'empty-square class {k:0112x}',flush=True)
                        empty_classes.add(k)
                if k not in known:
                    new.add(k);known.add(k)
                    if not args.seeds_only:
                        todo.append(k)
                    if len(new) <= 2:
                        print(f'new {args.family} class {len(new)}: {k:0112x}',flush=True)
            assert present_old
            histogram[count] += 1
    if args.new_masks is not None:
        write_table(args.new_masks,(f'{g:0112x}\n' for g in sorted(new)))
    if args.transitions is not None:
        write_table(args.transitions,(f'{s} {k:0112x} {v}\n'
                    for (s,k),v in sorted(transitions.items())))
    print(f'examined source orbits={tested} family searches={sum(histogram.values())}')
    print(f'unchanged={unchanged} alternative labelled configurations={alternatives}')
    print(f'solutions per template histogram={sorted(histogram.items())}')
    print(f'new orbits={len(new)} empty-square alternatives={empty_solutions} '
          f'empty-square orbits={len(empty_classes)}')
    print(f'distinct source-to-target orbit pairs={len(transitions)} '
          f'distinct labelled masks={len(memo)}')
    if least is not None:
        dist,idx,g,mask,h,k = least
        print(f'least changed edges for a new orbit={dist} seed index={idx} '
              f'template={mask:0112x} result={h:0112x}')


if __name__ == '__main__':
    main()
