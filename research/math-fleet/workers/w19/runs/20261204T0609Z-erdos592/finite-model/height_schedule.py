"""Finite ordered-tree schedule model for a static inside pair pattern.

This is a research model, not a Lean proof or an ordinal partition theorem.
It retains three pair-game clocks, actual common owner moves, and max-height
constraints for the two marked-leaf subsequences in each owner's tree.
"""
from functools import lru_cache

PAIRS = ((0, 1), (0, 2), (1, 2))
ROLES = (((0, 0), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (2, 1)))


def solve(hx, hy, height=None, *, certificate=True):
    hx, hy = tuple(hx), tuple(hy)
    c = len(hx) + 1
    assert len(hy) == c - 2
    k = height if height is not None else max((1,) + hx + hy)
    assert all(1 <= h <= k for h in hx + hy)
    end = 2 * c - 1
    heights = (hx, hy)

    def count(s, side):
        return (s + 1) // 2 if side == 0 else s // 2

    def turn(pair, clocks):
        s = clocks[pair]
        a, b = PAIRS[pair]
        if s < end:
            return a if s % 2 == 0 else b
        # C can finish precisely when both games involving C have exhausted
        # their cuts. Their remaining first-owner suffixes are then plain.
        c_finished = clocks[1] == end and clocks[2] == end
        if b == 2 and c_finished:
            return a
        return b

    @lru_cache(None)
    def search(clocks, pending):
        if clocks == (end, end, end):
            return ()
        for owner, roles in enumerate(ROLES):
            if not all(turn(pair, clocks) == owner for pair, _ in roles):
                continue
            counts = [count(clocks[p], side) for p, side in roles]
            totals = [c if side == 0 else c - 1 for _, side in roles]
            available = [clocks[p] < end and (clocks[p] % 2 == side)
                         for p, side in roles]
            if not any(available):
                continue
            cap = min([heights[side][n - 1]
                       for n, total, (_, side) in zip(counts, totals, roles)
                       if 0 < n < total] or [k])
            gap = cap if any(counts) else 0
            for mask in (3, 1, 2):
                if any(mask & (1 << j) and not available[j] for j in range(2)):
                    continue
                after = list(clocks)
                acc = list(pending)
                okay = True
                for j, (pair, side) in enumerate(roles):
                    n, total = counts[j], totals[j]
                    loc = 2 * owner + j
                    if 0 < n < total:
                        acc[loc] = max(acc[loc], gap)
                    if mask & (1 << j):
                        if n and acc[loc] != heights[side][n - 1]:
                            okay = False
                            break
                        after[pair] += 1
                        acc[loc] = 0
                if okay:
                    tail = search(tuple(after), tuple(acc))
                    if tail is not None:
                        return ((owner, mask, gap),) + tail if certificate else ()
        return None

    result = search((0, 0, 0), (0, 0, 0, 0, 0, 0))
    return result, search.cache_info()._asdict()


def verify(hx, hy, height, schedule):
    """Independently reconstruct all pair traces and all owner distances."""
    hx, hy = tuple(hx), tuple(hy)
    c, end = len(hx) + 1, 2 * len(hx) + 1
    clocks = [0, 0, 0]
    owner_events = [[], [], []]
    pair_events = [[], [], []]
    for step, (owner, mask, gap) in enumerate(schedule):
        c_finished = clocks[1] == end and clocks[2] == end
        for pair, side in ROLES[owner]:
            a, b = PAIRS[pair]
            expected = (a if clocks[pair] % 2 == 0 else b) if clocks[pair] < end else (
                a if b == 2 and c_finished else b)
            assert expected == owner, (step, pair, clocks, owner)
        assert gap == 0 if not owner_events[owner] else 1 <= gap <= height
        owner_events[owner].append((mask, gap))
        for local, (pair, side) in enumerate(ROLES[owner]):
            if mask & (1 << local):
                assert clocks[pair] < end and clocks[pair] % 2 == side
                pair_events[pair].append(owner)
                clocks[pair] += 1
    assert clocks == [end] * 3
    for pair, (a, b) in enumerate(PAIRS):
        assert pair_events[pair] == [a if i % 2 == 0 else b for i in range(end)]
    for owner, events in enumerate(owner_events):
        for local, (_, side) in enumerate(ROLES[owner]):
            marks = [i for i, (m, _) in enumerate(events) if m & (1 << local)]
            actual = tuple(max(events[j][1] for j in range(a + 1, b + 1))
                           for a, b in zip(marks, marks[1:]))
            assert actual == (hx if side == 0 else hy), (owner, local, actual)
    return True


if __name__ == '__main__':
    import argparse, itertools, json
    parser = argparse.ArgumentParser()
    parser.add_argument('--height', type=int, default=3)
    parser.add_argument('--cuts', type=int, default=4)
    parser.add_argument('--hx', type=str)
    parser.add_argument('--hy', type=str)
    args = parser.parse_args()
    if args.hx is not None:
        hx = tuple(map(int, args.hx.split(','))) if args.hx else ()
        hy = tuple(map(int, args.hy.split(','))) if args.hy else ()
        schedule, stats = solve(hx, hy, args.height)
        if schedule is not None:
            verify(hx, hy, args.height, schedule)
        print(json.dumps({'hx': hx, 'hy': hy, 'height': args.height,
                          'schedule': schedule, 'stats': stats}))
    else:
        rejected = []
        total = 0
        for form in itertools.product(range(1, args.height + 1), repeat=2*args.cuts-3):
            hx, hy = form[:args.cuts-1], form[args.cuts-1:]
            schedule, _ = solve(hx, hy, args.height)
            if schedule is None:
                rejected.append((hx, hy))
            else:
                verify(hx, hy, args.height, schedule)
            total += 1
        print(json.dumps({'height': args.height, 'cuts': args.cuts, 'total': total,
                          'rejected_count': len(rejected), 'rejected': rejected}))
