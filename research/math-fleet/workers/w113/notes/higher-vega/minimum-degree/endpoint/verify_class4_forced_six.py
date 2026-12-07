"""Verify both the nine support shapes and the tight-six reduction of class four."""
import itertools
import json
from pathlib import Path


ROWS = [30, 225, 1793, 1793, 225, 2322, 1554, 2322, 172, 2124, 2124, 1696]
SPECIAL = 2369
# first type, second type, forced landmark from first, from second, third cycle landmark
PROFILES = [
    (2076, 1794, 1, 4, 1),
    (2074, 228, 2, 3, 2),
    (2070, 232, 3, 2, 3),
    (2062, 1808, 4, 1, 4),
    (1665, 108, 5, 7, 5),
    (1569, 204, 7, 5, 7),
    (1185, 786, 9, 10, 9),
    (1298, 673, 9, 10, 10),
]


def slots(mask):
    return [i for i in range(12) if mask & (1 << i)]


def regenerate():
    types = [b for b in range(1 << 12) if b.bit_count() == 4
             and all(not b & ROWS[i] for i in slots(b))]
    initial = len(types)
    while True:
        keep = [b for b in types if all(
            any(not b & c and i in slots(c) for c in types) for i in slots(4095 ^ b))]
        if keep == types:
            return initial, types
        types = keep


def assert_cycle(vertices, adjacent):
    assert len(vertices) == 6 and len(set(vertices)) == 6
    edges = {v: [w for w in vertices if v != w and adjacent(v, w)] for v in vertices}
    assert all(len(ns) == 2 for ns in edges.values())
    path = [vertices[0], edges[vertices[0]][0]]
    while len(path) < 6:
        dest, = [v for v in edges[path[-1]] if v != path[-2]]
        assert dest not in path
        path.append(dest)
    assert path[0] in edges[path[-1]]
    return path


def main():
    census_bytes = Path(__file__).with_name("critical-landmark-census.json").read_bytes()
    base = json.loads(census_bytes)["4"]["classes"][4]
    assert base["rows"] == ROWS
    initial, types = regenerate()
    assert types == base["allowed_types"] and len(types) == 25
    required = set(ROWS) | {SPECIAL}
    options = set(types) - required
    assert len(required) == 9
    assert len(options) == 16
    assert options == {b for u, v, *_ in PROFILES for b in (u, v)}
    assert not ROWS[0] & (1 << 11) and ROWS[0] != ROWS[11]
    assert [c for c in types if {0, 11} <= set(slots(c))] == [SPECIAL]
    none = [0, 1, 2, 5, 9, 11]
    none_cycle = assert_cycle(none, lambda p, q: q in slots(ROWS[p]))
    assert len({ROWS[v] for v in none}) == 6
    assert all(len(set(slots(c)) & set(none)) == 2 for c in required)
    records = []
    for u, v, iu, iv, j in PROFILES:
        for b, partner, i in [(u, v, iu), (v, u, iv)]:
            assert i not in slots(b) and b not in ROWS
            assert [c for c in types if not (c & b) and i in slots(c)] == [partner]
        assert not (u & v)
        assert SPECIAL & u and SPECIAL & v
        code = {"x": u, "y": v, "z": SPECIAL}
        def adjacent(p, q):
            if isinstance(p, str) and isinstance(q, str):
                return {p, q} == {"x", "y"}
            if isinstance(q, str):
                p, q = q, p
            return q in slots(code[p] if isinstance(p, str) else ROWS[p])
        assert len({ROWS[0], ROWS[11], ROWS[j], SPECIAL, u, v}) == 6
        cycle = assert_cycle([0, 11, j, "z", "x", "y"], adjacent)
        A = (1 << 0) | (1 << j) | (1 << 11)
        def bound(c):
            return (A & c).bit_count() + int(not c & SPECIAL) + int(not c & u or not c & v)
        bound_by_type = {str(c): bound(c) for c in types}
        assert max(bound_by_type.values()) == 2
        assert all(bound(c) == 2 for c in required | {u, v})
        excluded = {c for c in options if bound(c) < 2}
        for a, b, *_ in PROFILES:
            if {a, b} != {u, v}:
                assert len({a, b} & excluded) == 1
        assert len(excluded) == 7
        assert {c for c in types if not (c & SPECIAL)} == {30, 172, 1554, 1696}
        records.append({"optional_edge_types": [u, v], "maximality_slots": [iu, iv],
                        "old_slots": [0, j, 11], "cycle": cycle,
                        "excluded_types": sorted(excluded), "upper_hits_by_type": bound_by_type})
    print(json.dumps({"source_commit": "635e9e589100912f60016985da0647acf99c7e2d",
                      "class_index": 4, "initial_independent_types": initial,
                      "allowed_types": types, "required_types": sorted(required),
                      "core_only_cycle": none_cycle, "optional_edge_profiles": records,
                      "candidate_positive_supports": [sorted(required)] +
                          [sorted(required | {u, v}) for u, v, *_ in PROFILES]},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
