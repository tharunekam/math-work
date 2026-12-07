"""Replay the five complete STS(13) tables and every triple of each deletion."""
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

data = json.loads(Path(__file__).with_name("witness.json").read_text())
planes = data["planes"]

def build(selection):
    table = {}
    for plane in selection:
        points, local = set(plane["points"]), {}
        assert len(points) == 13 and len(plane["lines"]) == 26
        for line in plane["lines"]:
            assert len(set(line)) == 3 and set(line) <= points
            for pair in combinations(line, 2):
                key = frozenset(pair)
                z, = set(line) - key
                assert key not in local and table.get(key, z) == z
                local[key] = table[key] = z
        assert len(local) == 78
    return table

def generated(seed, table):
    queue = list(seed)
    known = set(queue)
    for j, v in enumerate(queue):
        for u in queue[:j]:
            z = table.get(frozenset((u, v)))
            if z is not None and z not in known:
                queue.append(z)
                known.add(z)
    return known

def check_deletion(selection):
    table = build(selection)
    supports = [set(p["points"]) for p in selection]
    universe = set.union(*supports)
    sizes = Counter()
    violations = 0
    for seed in combinations(sorted(universe), 3):
        points = generated(seed, table)
        sizes[len(points)] += 1
        if len(points) > 13:
            violations += 1
            continue
        for support in supports:
            common = sorted(points & support)
            if len(common) < 3 or points <= support:
                continue
            if len(common) > 3 or table[frozenset(common[:2])] != common[2]:
                violations += 1
                break
    return {"triples": sum(sizes.values()), "hulls": dict(sorted(sizes.items())),
            "violations": violations}

table = build(planes)
supports = {p["shift"]: set(p["points"]) for p in planes}
union = set.union(*supports.values())
assert len(union) == 45 and len(table) == 3*122
for four in combinations(supports, 4):
    assert any(len(supports[p] & supports[q]) == 1 for p, q in combinations(four, 2))
ray_pairs = [supports[p] & supports[q] for p, q in combinations(supports, 2)]
assert sorted(map(len, ray_pairs)) == [1, 1] + [3]*8
assert len({tuple(sorted(r)) for r in ray_pairs if len(r) == 3}) == 8
partial = set(data["seed"])
for step in data["products"]:
    x,y,z,g = (step[k] for k in ("x","y","result","shift"))
    assert {x,y} <= partial and table[frozenset((x,y))] == z
    assert {x,y,z} <= supports[g]
    partial.add(z)
assert partial & supports[1] == {2,24,39,16} and 1 not in supports[1]
full = set(data["seed"])
for x,y,z in data["full_seed_closure_trace"]:
    assert {x,y} <= full and z not in full and table[frozenset((x,y))] == z
    full.add(z)
assert full == union == generated(data["seed"], table)
deletions = {p["shift"]: check_deletion([q for q in planes if q is not p]) for p in planes}
assert all(v["violations"] == 0 for v in deletions.values())
assert sum(v["triples"] for v in deletions.values()) == 47216
print(json.dumps({"points": len(union), "lines": len(table)//3, "seed_closure": len(full),
                  "deletions": deletions}, indent=2))
