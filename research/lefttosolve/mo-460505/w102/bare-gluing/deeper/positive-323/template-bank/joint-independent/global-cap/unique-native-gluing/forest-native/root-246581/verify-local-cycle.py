"""Replay the short-890 and the D(112)=1637 certificates for bare specimen 323.

Usage: python3 verify-local-cycle.py local-cycle-and-short-890.json
"""

from itertools import product
import json
from pathlib import Path
import sys

N = 3**7

def coordinates(x):
    return tuple((x // (3**i)) % 3 for i in range(7))

def encode(digits):
    return sum(d * 3**i for i, d in enumerate(digits))

coords = [coordinates(x) for x in range(N)]
neg = [encode((-d) % 3 for d in coordinates(x)) for x in range(N)]

def add(x, y):
    return encode((a + b) % 3 for a, b in zip(coords[x], coords[y]))

def projective(x):
    return min(x, neg[x])

def signed_arms(d, t):
    return {projective(x) for x in (d, add(d, t), add(d, neg[t]))}

def original_signed_map():
    rows = ["010000","000010","211222","001000","100000","011111","000000","000100","000001"]
    phases = [2,2,0,2,0,1,0,0,1]
    triples = ["018","238","458","678","027","147","367","587","034",
               "154","274","684","046","136","286","576","053","123",
               "463","783","065","185","245","375","071","261","351",
               "481","082","172","342","562","160","250","380","470"]
    horizontal = [3 * int(s, 3) for s in rows]
    table = {1: 0}
    for triple in triples:
        a, b, c = map(int, triple)
        pts = (horizontal[a] + phases[a], horizontal[b] + phases[b],
               horizontal[c] + (phases[c] + 1) % 3)
        total = add(add(pts[0], pts[1]), pts[2])
        for i, x in enumerate(pts):
            k = projective(add(x, neg[pts[(i+1) % 3]]))
            assert table.setdefault(k, total) == total
    assert len(table) == 109 and table[35] == 112
    return table

def check_short(certificate):
    base = original_signed_map()
    local = certificate["nonshort_890"]
    assert {int(k): v for k, v in local["base_rules"]} == {
        k: base[k] for k, _ in local["base_rules"]
    }
    assert 890 not in base
    rules = dict(base)
    rules[890] = 0
    seen = set(local["seed"])
    assert seen == {0, 4, 890}
    assert add(add(0, 890), 4) != 0
    for x, y, d, t, z in local["ordered_joins"]:
        assert x != y and {x, y} <= seen and z not in seen
        assert projective(add(x, neg[y])) == d
        assert rules[d] == t == add(add(x, y), z)
        seen.add(z)
    assert len(seen) == 28 and seen == set(local["distinct_final_points"])

def span_coordinates(basis):
    vectors = {}
    for cs in product(range(3), repeat=3):
        x = 0
        for c, b in zip(cs, basis):
            x = add(x, (0, b, neg[b])[c])
        vectors[cs] = x
    return vectors

def check_templates(cert):
    actual = span_coordinates(cert["base"])
    to_coordinates = {v: cs for cs, v in actual.items()}
    assert len(to_coordinates) == 27
    host_axes = {projective(v) for v in actual.values() if v}
    reg = cert["checked_local_regime"]
    tables = {tuple(map(tuple, row)) for row in reg["templates"]}
    assert len(tables) == 6
    ref = dict(reg["templates"][0])
    assert set(ref) == host_axes and ref[35] == 112 and ref[112] == 1637

    # Precompute all pair additions on H. The 11,232 changes of basis use
    # only these 27 physical points.
    sums = {(a,b): add(a,b) for a in actual.values() for b in actual.values()}
    entries = [(to_coordinates[d], to_coordinates[t]) for d,t in ref.items()]
    vectors = [x for x in actual.values() if x]
    all_tables = set()
    bases_used = 0
    for a in vectors:
        for b in vectors:
            if b in (a, neg[a]):
                continue
            plane = {sums[x,y] for x in (0,a,neg[a]) for y in (0,b,neg[b])}
            for c in vectors:
                if c in plane:
                    continue
                bases_used += 1
                images = {}
                for i, x in enumerate((0,a,neg[a])):
                    for j, y in enumerate((0,b,neg[b])):
                        for k, z in enumerate((0,c,neg[c])):
                            images[i,j,k] = sums[sums[x,y],z]
                all_tables.add(tuple(sorted((projective(images[d]), images[t]) for d,t in entries)))
    one = [row for row in all_tables if dict(row)[35] == 112]
    both = {row for row in one if dict(row)[112] == 1637}
    assert (bases_used, len(all_tables), len(one)) == (11232,3744,108)
    assert both == tables
    live = [dict(row) for row in both if dict(row)[890] != 0]
    assert len(live) == 2 and {row[832] for row in live} == {35,58}
    assert all(all(row[d] == 0 for d in (755,778,909,967)) for row in live)
    # A separate geometric reconstruction enumerates only the third cycle arm.
    first, second = signed_arms(35,112), signed_arms(112,1637)
    assert first.isdisjoint(second) and second == {112,801,944}
    cyclic = set()
    for d in first:
        for t in (d, neg[d]):
            third = signed_arms(projective(1637), t)
            assert not ((first | second) & third) and third <= host_axes
            value = {x: 112 if x in first else 1637 if x in second
                      else t if x in third else 0 for x in host_axes}
            cyclic.add(tuple(sorted(value.items())))
    assert cyclic == tables

if __name__ == "__main__":
    data = json.loads(Path(sys.argv[1]).read_text())
    check_short(data)
    check_templates(data)
    print("109 original signs, 25 physical joins, 28 distinct points; "
          "11232 bases, 3744 designs, 6 initial tables, 2 final tables, 4 mandatory shorts")
