"""Select pivots for bounded C4/C8 proof search and export a replayable decision map.

Pivot selection only changes the order in which vertices are saturated. For every
selected pivot, all feasible combinations of existing neighbors are enumerated.
The names of fresh neighbors are consecutive. The checked artifact is the map,
not the heuristic's estimate of subtree cost.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def forbidden(rows, start):
    banned = 0
    stack = [(start, 1 << start, 0)]
    while stack:
        at, used, depth = stack.pop()
        choices = rows[at] & ~used
        if depth in (2, 6):
            banned |= choices
        if depth < 6:
            for index in members(choices):
                stack.append((index, used | (1 << index), depth + 1))
    return banned


def generate(rows, vertex, named, bound):
    missing = 4 - rows[vertex].bit_count()
    indices = list(members(named))
    for count in range(max(0, len(rows) + missing - bound), min(missing, len(indices)) + 1):
        for old in combinations(indices, count):
            updated = list(rows)
            for other in old:
                if forbidden(updated, vertex) & (1 << other):
                    break
                updated[vertex] |= 1 << other
                updated[other] |= 1 << vertex
            else:
                for _ in range(missing - count):
                    updated[vertex] |= 1 << len(updated)
                    updated.append(1 << vertex)
                yield tuple(updated)
                continue
            yield None


def choose(rows, bound, weight):
    active = sum(1 << i for i, row in enumerate(rows) if row.bit_count() < 4)
    if not active:
        raise ValueError(f"counterexample: {rows}")
    seen = set()
    candidates = []
    for i in members(active):
        # Equal rows permit exchange of the two vertex names, so measure just one.
        # The chosen vertex retains its full list of neighbor choices.
        if rows[i] in seen:
            continue
        seen.add(rows[i])
        legal = active & ~rows[i] & ~(1 << i) & ~forbidden(rows, i)
        slack = legal.bit_count() + bound - len(rows) - (4 - rows[i].bit_count())
        if slack < 0:
            return i, [], 0, True
        candidates.append((slack, i, legal))
    best = None
    for _, i, legal in sorted(candidates):
        children = []
        rejected = 0
        cost = 0
        for child in generate(rows, i, legal, bound):
            if child is None:
                rejected += 1
                cost += 1
            else:
                children.append(child)
                cost += weight
            if best and cost >= best[0]:
                break
        else:
            best = cost, i, children, rejected
    assert best is not None
    return *best[1:], False


def run(bound, weight):
    counts = Counter()
    pivots = {}
    def visit(rows):
        i, children, rejected, short = choose(rows, bound, weight)
        counts['nodes'] += 1
        counts['rejected_extensions'] += rejected
        counts['shortages'] += int(short)
        pivots[','.join(map(str, rows))] = i
        for child in children:
            visit(child)
    visit((0,))
    return {'bound': bound, 'weight': weight, 'counts': counts, 'pivots': pivots}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('output', type=Path)
    p.add_argument('--bound', type=int, default=20)
    p.add_argument('--weight', type=int, default=12)
    args = p.parse_args()
    result = run(args.bound, args.weight)
    args.output.write_text(json.dumps(result, separators=(',', ':')) + '\n')
    print(json.dumps(result['counts']))
