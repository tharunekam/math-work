"""Check the two-plane contradiction from its bare physical flags, using coordinatewise arithmetic.

Run with the three positional paths TWO_PLANES.json BARE_PHYSICAL_FLAGS_0.json FIXED_HOST_QUOTIENT.json.
"""
import base64
import hashlib
import json
import sys
import zlib
from pathlib import Path


def load(path):
    return json.loads(Path(path).read_bytes())


def coord(x):
    assert 0 <= x < 3**7
    return [(x // (3**i)) % 3 for i in range(7)]


def signed_sum(*points):
    return sum((sum(v) % 3) * 3**i for i, v in enumerate(zip(*(coord(p) for p in points))))


def opposite(x):
    return signed_sum(x, x)


def axis(x, y):
    diff = signed_sum(x, opposite(y))
    return min(diff, opposite(diff))


def arms(d, t):
    return {axis(d, 0), axis(d, t), axis(d, opposite(t))}


def check(witness, shard, source):
    data = zlib.decompress(base64.b64decode(shard["flags_zlib_base64"], validate=True))
    c = witness["certificate"]
    assert shard["plane_start"] == 0
    assert hashlib.sha256(data).hexdigest() == shard["sha256"] == c["sha256_bare_shard"]
    assert len(data) == shard["planes"] * 2187
    catalogue = source["catalogue"]
    signed = {1: 0}
    for i, j, k in catalogue["specification"]:
        pts = []
        for offset, row in enumerate((i, j, k)):
            flat = int("".join(str(x) for x in catalogue["rows"][row]), 3)
            pts.append(3 * flat + (catalogue["phases"][row] + (offset == 2)) % 3)
        total = signed_sum(*pts)
        for u, v in zip(pts, pts[1:] + pts[:1]):
            direction = axis(u, v)
            assert signed.setdefault(direction, total) == total
    assert len(signed) == 109
    for d, total in c["condition"]:
        assert 0 < d <= opposite(d) and d == min(arms(d, total))
        for a in arms(d, total):
            assert signed.setdefault(a, total) == total
    observed = {}
    inside_joins = exterior_joins = base_flags = 0
    for plane in c["physical_trace"]:
        f = plane["fragment"]
        local = {}
        for kind, *s in plane["trace"]:
            if kind == "base":
                fragment, u, truth = s
                assert f == fragment and data[2187*f+u] == truth and truth in (1, 2)
                base_flags += 1
            else:
                x, y, d, total, u = s
                assert x != y and local[x] == 1 and axis(x, y) == d
                assert signed[d] == total and signed_sum(x, y, u) == total
                assert len({x, y, u}) == 3
                if kind == "inside":
                    assert local[y] == 1
                    truth = 1
                    inside_joins += 1
                else:
                    assert kind == "outside" and local[y] == 2
                    truth = 2
                    exterior_joins += 1
            assert local.setdefault(u, truth) == truth
        assert all(local[y] == sign for y, sign in plane["targets"])
        observed[f] = local
    (left, right) = [r["fragment"] for r in c["physical_trace"]]
    delta = c["translation"]
    common = c["common"]
    assert len(set(common)) == len(common) >= 4
    for u in common:
        assert observed[left][u] == observed[right][signed_sum(u, delta)] == 1
    separate = c["distinguishing"]
    assert observed[left][separate] == 1 and observed[right][signed_sum(separate, delta)] == 2
    primary = set()
    for d, total in source["primary_tables"][0]:
        primary.add((min(arms(d, total)), total))
    leftover = sorted(set(map(tuple, c["condition"])) - primary)
    assert leftover == list(map(tuple, witness["native_consequence"]["two"]))
    assert witness["native_consequence"]["full"] == [1378]
    assert inside_joins + exterior_joins == witness["statistics"]["joins"]
    assert base_flags == witness["statistics"]["base_flags"]
    return {"inside_joins": inside_joins, "exterior_joins": exterior_joins,
            "bare_physical_flags": base_flags, "intersection_points": common,
            "translated_intersection": [signed_sum(x, delta) for x in common],
            "separation": [separate, signed_sum(separate, delta)],
            "conditional_forbidden_pair": leftover}


if __name__ == "__main__":
    assert len(sys.argv) == 4
    print(json.dumps(check(*(load(path) for path in sys.argv[1:])), sort_keys=True))
