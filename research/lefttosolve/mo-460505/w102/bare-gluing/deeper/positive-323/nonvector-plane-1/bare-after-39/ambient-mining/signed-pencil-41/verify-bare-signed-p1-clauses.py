"""Replay a bare signed-clause packet directly in (F_3)^7. No search module imports."""
import argparse
import hashlib
import json
from pathlib import Path


def add(x, y):
    acc = 0
    place = 1
    for _ in range(7):
        acc += ((x % 3 + y % 3) % 3) * place
        x //= 3
        y //= 3
        place *= 3
    return acc


def sub(x, y):
    return add(x, add(y, y))


def direction(v):
    return min(v, add(v, v))


def encode(row):
    n = 0
    for x in row:
        n = 3 * n + x
    return n


def raw_catalogue(cat):
    output = {1: 0}
    for i, j, k in cat["specification"]:
        xs = [encode(cat["rows"][a] + [(cat["phases"][a] + phase) % 3])
              for a, phase in [(i, 0), (j, 0), (k, 1)]]
        t = add(add(xs[0], xs[1]), xs[2])
        for ix in range(3):
            d = direction(sub(xs[ix], xs[(ix + 1) % 3]))
            assert output.setdefault(d, t) == t
    assert len(output) == 109
    return output


def extensions(original, cells):
    ds = dict(original)
    for d, t in cells:
        assert 0 < d < 2187 and 0 <= t < 2187 and direction(d) == d
        orbit = {d, direction(add(d, t)), direction(sub(d, t))}
        assert 0 not in orbit and d == min(orbit)
        for e in orbit:
            assert ds.setdefault(e, t) == t
    return ds


def root_closure(seed, ds):
    q = list(seed)
    seen = set(q)
    for i, y in enumerate(q):
        for x in q[:i]:
            t = ds.get(direction(sub(x, y)))
            if t is None:
                continue
            z = sub(t, add(x, y))
            if z not in seen:
                seen.add(z)
                q.append(z)
                if len(q) == 28:
                    return True
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("catalogue", type=Path)
    ap.add_argument("packet", type=Path)
    args = ap.parse_args()
    cat = json.loads(args.catalogue.read_text())["catalogue"]
    original = raw_catalogue(cat)
    rows = json.loads(args.packet.read_text())["rows"]
    distinct = set()
    hist = {}
    for row in rows:
        signs = row["signs"]
        key = tuple((d, t) for d, t in signs)
        assert key not in distinct
        distinct.add(key)
        assert row["cells"] == [d * 2187 + t for d, t in signs]
        ds = extensions(original, signs)
        w = row["witness"]
        ordered = list(w["seed"])
        seen = set(ordered)
        assert len(ordered) == len(seen) == 3
        assert w["reason"] == "above-27" and len(w["joins"]) == 25
        for x, y, d, t, z in w["joins"]:
            assert x != y and x in seen and y in seen and z not in seen
            assert all(0 <= v < 2187 for v in [x, y, z])
            assert direction(sub(x, y)) == d and ds[d] == t
            assert add(add(x, y), z) == t
            seen.add(z)
            ordered.append(z)
        assert len(seen) == 28 and ordered == w["points"]
        for i in range(len(signs)):
            assert not root_closure(w["seed"], extensions(original, signs[:i] + signs[i + 1:]))
        hist[len(signs)] = hist.get(len(signs), 0) + 1
    print(json.dumps({"clauses": len(rows), "joins": 25 * len(rows),
                      "clause_arities": hist,
                      "packet_sha256": hashlib.sha256(args.packet.read_bytes()).hexdigest()},
                     sort_keys=True))


if __name__ == "__main__":
    main()
