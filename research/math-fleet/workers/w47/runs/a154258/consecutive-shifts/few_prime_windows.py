"""Compute sharp interval lengths for two or three translates of the eligible shift set."""
import argparse
from functools import cache
from itertools import combinations_with_replacement
from collections import defaultdict
import json

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('prime_count', type=int, choices=(2,3))
COUNT = parser.parse_args().prime_count
WIDTH = {2:18, 3:47}[COUNT]
THRESHOLD = (5*(WIDTH-1)+2)//2+1
INITIAL = (0, 0, 0, 0, 0)


@cache
def next_carries(state, phase, digit):
    u, v, linear, stage, k = state
    linear_options = [(linear, 0)]
    if not linear:
        linear_options.append((1 if phase % 3 == 0 else 2, 5))
    if stage == 0:
        square_options = [(0, 0, 0)]
        if phase % 2 == 1:
            square_options.append((1, (phase-1)//2, 1))
    elif stage == 1:
        square_options = [(2, k, 0)]
    elif stage == 2:
        square_options = [(3, k, 1)]
    else:
        square_options = [(3, k, 0)]
    choices = []
    for after_linear, linear_weight in linear_options:
        for after_stage, after_k, square_weight in square_options:
            w = u + v + 5*digit - linear_weight - square_weight
            if min(w, u) >= THRESHOLD or max(w, u) <= -THRESHOLD:
                continue
            choices.append((w, u, after_linear, after_stage, after_k))
    return choices


def membership_mask(states):
    bits = 0
    for u, v, linear, stage, k in states:
        if stage != 3 or not linear or (linear == 1 and k % 3 == 0):
            continue
        value = -(u + v + (2 if k % 2 == 0 else -2))
        if value % 5 == 0 and 0 <= value // 5 < WIDTH:
            bits |= 1 << (value // 5)
    return bits


def prefix_length(mask):
    # First absent offset is the number of trailing one bits.
    return (mask ^ (mask+1)).bit_length()-1


def solve():
    start = (0, 0, 0, frozenset({INITIAL}))
    agenda, seen = [start], {start}
    masks = [defaultdict(set), defaultdict(set)]
    for phase, parity, tag, live in agenda:
        if phase == 1:
            small = [0, 1, 2, 3, 3, 4, 5, 5, 5][tag]
            masks[parity][membership_mask(live)].add(small)
        for digit in (0, 1):
            after = frozenset(result for src in live for result in next_carries(src, phase, digit))
            to = ((phase-1) % 12, parity ^ (digit * int(phase % 3 != 0)), min(8, 2*tag+digit), after)
            if to not in seen:
                seen.add(to)
                agenda.append(to)

    fib = [0, 1]
    while fib[-1] <= WIDTH:
        fib.append(fib[-1]+fib[-2])
    small_shifts = {f+g*g for i,f in enumerate(fib[2:],2) for j,g in enumerate(fib[2:],2)
                    if i % 3 or j % 3}
    # All smaller negative anchors have empty masks; retain one from each parity.
    for x in range(-WIDTH-1, 0):
        mask = sum(1<<j for j in range(WIDTH) if x+j in small_shifts)
        masks[x % 2][mask].add(x)

    rows = []
    for parity in (0, 1):
        from itertools import product
        best, winners = -1, set()
        entries = list(masks[parity].items())
        target = {2: (17, 16), 3: (46, 45)}[COUNT][parity]
        floor = (1 << target)-1
        for indices in combinations_with_replacement(range(len(entries)),COUNT-1):
            prefix = 0
            for idx in indices:
                prefix |= entries[idx][0]
            missing = floor & ~prefix
            for last in range(indices[-1], len(entries)):
                tail = entries[last][0]
                if tail & missing != missing:
                    continue
                length = prefix_length(prefix | tail)
                if length > best:
                    best, winners = length, set()
                if length == best:
                    tags = [entries[idx][1] for idx in (*indices,last)]
                    winners.update(tuple(sorted(w)) for w in product(*tags))
        expected = ({(-4,2),(-2,2)}, {(-3,3),(-1,3)}) if COUNT == 2 else (
            {(-10,-4,2)}, {(-9,-3,3)})
        assert (best,winners) == (target,expected[parity])
        for anchors in winners:
            assert all(any(x+j in small_shifts for x in anchors) for j in range(best))
        rows.append({"anchor_parity":parity, "distinct_masks":len(masks[parity]),
                     "max_consecutive":best, "all_extremal_anchors":sorted(winners)})
    print(json.dumps({"width":WIDTH,"absorbing_threshold":THRESHOLD,
        "reachable_states":len(seen),"directed_transitions":2*len(seen),"parities":rows},indent=2))


if __name__ == "__main__":
    solve()
