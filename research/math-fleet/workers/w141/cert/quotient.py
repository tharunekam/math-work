"""A replayable DAG for bounded square-free, eight-cycle-free degree-four graph search.

The keys only index possible isomorphisms. Every reuse has a full injection of
vertex names, checked edge-by-edge. The search may choose any unsaturated pivot.
"""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from choose_pivot import forbidden, members


def colors(rows):
    cl = [r.bit_count() for r in rows]
    while True:
        signatures = [(cl[i], tuple(sorted(cl[j] for j in members(r)))) for i, r in enumerate(rows)]
        table = {s: i for i, s in enumerate(sorted(set(signatures)))}
        new = [table[s] for s in signatures]
        if len(set(new)) == len(set(cl)):
            return new, tuple(sorted(signatures))
        cl = new


def iso(old, new, a, b):
    n = len(old)
    image = [-1] * n
    by_color = defaultdict(int)
    for i, c in enumerate(b):
        by_color[c] |= 1 << i
    choices = [by_color[c] for c in a]
    def visit(left, free):
        if not left:
            return True
        best = min(members(left), key=lambda i: ((choices[i] & free).bit_count(), -old[i].bit_count(), i))
        for j in members(choices[best] & free):
            next_free = free ^ (1 << j)
            next_left = left ^ (1 << best)
            previous = choices[:]
            image[best] = j
            for i in members(next_left):
                choices[i] &= new[j] if old[best] & (1 << i) else ~new[j]
            if visit(next_left, next_free):
                return True
            choices[:] = previous
        return False
    if not visit((1 << n) - 1, (1 << n) - 1):
        return None
    assert sorted(image) == list(range(n))
    assert all(sum(1 << image[j] for j in members(r)) == new[image[i]] for i, r in enumerate(old))
    return image


def candidates(rows, bound, strategy):
    under = sum(1 << j for j, r in enumerate(rows) if r.bit_count() < 4)
    assert under
    options = []
    for i in members(under):
        l = under & ~rows[i] & ~(1 << i) & ~forbidden(rows, i)
        missing = 4 - rows[i].bit_count()
        slack = l.bit_count() + bound - len(rows) - missing
        if slack < 0:
            return i, [], True
        options.append((slack, i, l, missing))
    best = None
    for _, i, l, missing in sorted(options):
        branches = []
        cost = 0
        for take in range(max(0, missing + len(rows) - bound), min(missing, l.bit_count()) + 1):
            for old in combinations(members(l), take):
                fresh = missing - take
                ext = list(rows)
                for j in old:
                    if forbidden(ext, i) & (1 << j):
                        break
                    ext[i] |= 1 << j
                    ext[j] |= 1 << i
                else:
                    for _ in range(fresh):
                        ext[i] |= 1 << len(ext)
                        ext.append(1 << i)
                    branches.append((old, tuple(ext)))
                    cost += max(1, strategy)
                    continue
                branches.append((old, None))
                cost += 1
            if best and cost >= best[0]:
                break
        if best is None or cost < best[0]:
            best = cost, i, branches
        if strategy == 0:
            break
    return best[1], best[2], False


def build(bound, strategy):
    index, nodes = defaultdict(list), []
    counts = Counter()
    def visit(rows):
        coloring, key = colors(rows)
        for idx, old, old_col in index[key]:
            image = iso(old, rows, old_col, coloring)
            if image is not None:
                counts['isomorphic_reuses'] += 1
                return idx, image
        idx = len(nodes)
        index[key].append((idx, rows, coloring))
        node = {'rows': rows}
        nodes.append(node)
        i, branches, shortage = candidates(rows, bound, strategy)
        node.update(pivot=i, shortage=shortage, extensions=[])
        counts['states'] += 1
        counts['shortages'] += int(shortage)
        for old, ext in branches:
            if ext is None:
                node['extensions'].append([old, None])
                counts['rejected_extensions'] += 1
            else:
                child, perm = visit(ext)
                node['extensions'].append([old,child,perm])
        return idx, None
    visit((0,))
    return {'bound':bound, 'rule':strategy, 'counts':counts, 'nodes':nodes}

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--bound', type=int, default=20)
    p.add_argument('--rule', type=int, default=0)
    args = p.parse_args()
    result = build(args.bound, args.rule)
    args.output.write_text(json.dumps(result, separators=(',', ':')) + '\n')
    print(result['counts'])
