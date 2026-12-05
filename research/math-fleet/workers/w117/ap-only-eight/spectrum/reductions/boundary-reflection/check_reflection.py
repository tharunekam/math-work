#!/usr/bin/env python3
"""Check the exact reflection of the canonical Original278 formula and all positive-RUP rows."""
import argparse
import hashlib
import json
from pathlib import Path
import struct


FORMULA_SHA = "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
HINT_SHA = "801d83c4f7786ec908f353e92515bd5681e5a3f81de63183fc619ea94ea4f9f4"


def dimacs(path):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == FORMULA_SHA
    lines = data.decode("ascii").splitlines()
    assert lines[0] == "p cnf 278 21602"
    parsed = [list(map(int, line.split())) for line in lines[1:]]
    assert len(parsed) == 21602 and all(row[-1] == 0 for row in parsed)
    return [row[:-1] for row in parsed]


def reflect(row):
    if 1 in row:
        return None
    return [(1 if x > 0 else -1) * (280 - abs(x)) for x in row if x != -1]


def check_rup(rows, clause, hints):
    true = {-x for x in clause}
    for ordinal, index in enumerate(hints):
        assert 1 <= index <= len(rows)
        reason = rows[index-1]
        assert not any(x in true for x in reason)
        live = [x for x in reason if -x not in true]
        if not live:
            assert ordinal + 1 == len(hints)
            return
        assert len(live) == 1
        true.add(live[0])
    raise ValueError("A positive-hint derivation stopped before a contradiction")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("original", type=Path)
    p.add_argument("hints", type=Path)
    args = p.parse_args()
    base = dimacs(args.original)
    pool = base + [[1], [-2], [-3]]
    data = args.hints.read_bytes()
    assert hashlib.sha256(data).hexdigest() == HINT_SHA and len(data) % 2 == 0
    words = tuple(x[0] for x in struct.iter_unpack("<H", data))
    pos = 0
    bins = {}
    for source in base:
        size = words[pos]
        hints = words[pos+1:pos+1+size]
        pos += size + 1
        reflected = reflect(source)
        assert (reflected is None) == (size == 0)
        if reflected is not None:
            check_rup(pool, reflected, hints)
        bins[size] = bins.get(size, 0) + 1
    assert pos == len(words) and bins == {0: 17, 1: 21445, 2: 139, 3: 1}
    print(json.dumps({"formula_sha256": FORMULA_SHA, "rows": len(base),
                      "conditional_boundary": [1, -2, -3], "hint_lengths": bins,
                      "packed_hints_sha256": HINT_SHA}, sort_keys=True))


if __name__ == "__main__":
    main()
