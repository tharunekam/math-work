"""Compare the native dominance table to direct profile testing on a complete small horizon."""
from __future__ import annotations

import argparse
from collections import Counter
from functools import cache
import json
import subprocess
from pathlib import Path


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for value in range(total + 1):
        for tail in compositions(total - value, parts - 1):
            yield (value,) + tail


def reference(size, horizon, cap):
    domains = {}
    for m in range(2, 6):
        budgets = []
        for c in compositions(size, m):
            costs = [-((328 - r) // m + 1) for r in range(m)]
            for i, a in enumerate(c):
                costs[2*i % m] += a * (a+1) // 2
                for j, b in enumerate(c[:i]):
                    costs[(i+j) % m] += a*b
            if min(costs) >= 0:
                budgets.append(tuple(costs))
        domains[m] = budgets

    @cache
    def has_profile(m, waste):
        return any(all(a >= b for a,b in zip(row,waste)) for row in domains[m])

    visited = admitted = survivors = furthest = 0
    def visit(points):
        nonlocal visited, admitted, survivors, furthest
        visited += 1
        multiplicity = Counter(a+b for i,a in enumerate(points) for b in points[:i+1])
        if cap:
            ordered = Counter(a+b for a in points for b in points)
            if max(ordered.values()) > 7:
                return
        for m in range(2, 6):
            spent = [0] * m
            for s, count in multiplicity.items():
                spent[s % m] += count - (s <= 328)
            if not has_profile(m, tuple(spent)):
                return
        admitted += 1
        gap = next(i for i in range(horizon + 2) if i == horizon + 1 or i not in multiplicity)
        furthest = max(gap, furthest)
        if gap > horizon:
            survivors += 1
        elif len(points) < size:
            for n in range(points[-1] + 1, gap + 1):
                visit(points + (n,))
    visit((0,))
    return dict(size=size, horizon=horizon, use_ordered_cap=cap, visits=visited,
                admitted_prefixes=admitted, survivors=survivors,
                maximum_gap_capped_at_horizon_plus_one=furthest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    jobs = []
    # A positive test exercises expansion, profile compatibility, and both cap settings.
    for size, horizon, cap in [(26, 18, 0), (27, 15, 1)]:
        direct = reference(size, horizon, cap)
        raw = subprocess.check_output([str(args.executable.resolve()), str(size),
                                       str(horizon), str(cap)], text=True)
        native = json.loads(raw)
        assert direct == native, (direct, native)
        assert native["survivors"] > 0
        jobs.append(native)
    result = json.dumps(jobs, indent=2) + '\n'
    print(result, end='')
    if args.out:
        args.out.write_text(result)


if __name__ == '__main__':
    main()
