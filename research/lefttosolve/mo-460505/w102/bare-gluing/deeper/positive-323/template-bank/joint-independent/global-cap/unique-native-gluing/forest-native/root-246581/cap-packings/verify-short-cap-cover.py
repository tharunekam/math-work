#!/usr/bin/env python3
"""Verify necessary cap bounds through direct seven-ternary-coordinate arithmetic."""
import json
import sys
from itertools import combinations

def decode(x):
    return tuple(x // (3 ** i) % 3 for i in range(7))

def encode(x):
    return sum(v * 3 ** i for i, v in enumerate(x))

def representative(v):
    return min(encode(v), encode(tuple((-a) % 3 for a in v)))

def other_points(a, b):
    x, y = decode(a), decode(b)
    return {representative(tuple((i + c * j) % 3 for i, j in zip(x, y))) for c in [1, -1]}

def check(data):
    space = {representative(decode(i)) for i in range(1, 2187)}
    assert len(space) == 1093
    for world in data["examples"]:
        rows = { (q["support"], q["original_id"]): q for q in world["selected_rows"] }
        assert len(rows) == len(world["selected_rows"])
        for case in world["capacity_proofs"]:
            facts = {1}
            for key in case["rows"]:
                tab = rows[tuple(key)]["physical_signed_table"]
                assert len(tab) == len({d for d,t in tab}) == 13
                short = {d for d,t in tab if t == 0}
                assert len(short) == 4
                facts.update(short)
            cert = case["certificate"]
            assert facts == set(cert["required"])
            sec = set().union(*(other_points(a,b) for a,b in combinations(facts,2)))
            assert not facts & sec and len(sec) == cert["secant_points"]
            optional = space - facts - sec
            assert len(optional) == cert["optional_point_count"]
            blocks = cert["clique_partition"]
            assert set().union(*(set(block) for block in blocks)) == optional
            assert sum(map(len, blocks)) == len(optional)
            for block in blocks:
                assert block
                assert all(other_points(a,b) & facts for a,b in combinations(block,2))
            ub = len(facts) + len(blocks)
            assert ub == cert["upper_bound"] < 112
            print(f"19#{world['root']}: {len(case['rows'])} hosts, {len(facts)} required short points, {len(blocks)} optional cliques, maximum cap {ub}")
if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as handle:
        check(json.load(handle))
