"""Verify the profile by ordered differences and exact hypergraph hitting sets."""
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import argparse
import csv
import json
from pathlib import Path
import numpy as np


def minimum(edges, allowed):
    eligible = [set(e) & allowed for e in edges]
    if any(not s for s in eligible):
        return None
    incidence = defaultdict(set)
    for i, s in enumerate(eligible):
        for v in s:
            incidence[v].add(i)
    left = set(range(len(eligible)))
    result = 0
    while left:
        first = min(left)
        comp = {first}
        stack = [first]
        while stack:
            i = stack.pop()
            for v in eligible[i]:
                for j in incidence[v] - comp:
                    comp.add(j)
                    stack.append(j)
        left -= comp
        ids = {t: k for k, t in enumerate(sorted(comp))}
        choices = []
        for i in sorted(comp):
            choices.append(tuple(sorted({sum(1 << ids[t] for t in incidence[v])
                                         for v in eligible[i]})))

        @lru_cache(maxsize=None)
        def solve(rem):
            if not rem:
                return 0
            i = (rem & -rem).bit_length()-1
            return 1 + min(solve(rem & ~mask) for mask in choices[i])

        result += solve((1 << len(comp))-1)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("marks", type=Path)
    parser.add_argument("profile", type=Path)
    args = parser.parse_args()
    m = np.array(list(map(int, args.marks.read_text().split())), dtype=np.int64)
    n = len(m)
    if n != 2049 or np.any(m[:-1] >= m[1:]):
        raise ValueError("Unexpected input ruler")
    lower, upper = np.triu_indices(n, 1)
    d = m[upper]-m[lower]
    perm = np.argsort(d)
    d = d[perm]
    lower, upper = lower[perm], upper[perm]
    if np.any(d[:-1] == d[1:]):
        raise ValueError("Repeated old difference")
    idx = {int(y): i for i, y in enumerate(m)}
    expected = [x for x in range(int(m[8])) if x not in idx]
    with args.profile.open() as f:
        table = list(csv.DictReader(f))
    assert list(map(lambda r: int(r["inserted_mark"]), table)) == expected
    vals, feas, midpoint_count = [], [], 0
    for x, row in zip(expected, table):
        z = m-x
        matches = np.searchsorted(d, np.abs(z))
        regs = set()
        for i in np.flatnonzero(d[matches] == np.abs(z)):
            k = matches[i]
            a, c = (upper[k], lower[k]) if z[i] > 0 else (lower[k], upper[k])
            regs.add((int(a), min(int(i), int(c)), max(int(i), int(c))))
        mid = {tuple(sorted((i, idx[2*x-int(y)]))) for i, y in enumerate(m)
               if 2*x-int(y) in idx}
        assert len(regs) == int(row["regular_collisions"]) and len(mid) == int(row["midpoint_collision"])
        edges = [set(triple) for triple in regs] + [set(pair) for pair in mid]
        cost = minimum(edges, set(range(n)))
        late = minimum(edges, set(np.flatnonzero(m>x).tolist()))
        assert cost == int(row["free_deletions"])
        assert ("infeasible" if late is None else str(late)) == row["deletions_above_inserted_mark"]
        vals.append(cost)
        feas.append(late)
        midpoint_count += len(mid)
    digest = lambda p: sha256(p.read_bytes()).hexdigest()
    print(json.dumps(dict(marks_sha256=digest(args.marks), profile_sha256=digest(args.profile),
               insertions=len(table), midpoint_cases=midpoint_count, free_min=min(vals), free_max=max(vals),
               minimizers=[x for x,v in zip(expected,vals) if v==min(vals)],
               maximizers=[x for x,v in zip(expected,vals) if v==max(vals)],
               later_only_infeasible=sum(v is None for v in feas),
               later_only_strictly_more=sum(v is not None and v>w for v,w in zip(feas,vals))), indent=2))


if __name__ == "__main__":
    main()
