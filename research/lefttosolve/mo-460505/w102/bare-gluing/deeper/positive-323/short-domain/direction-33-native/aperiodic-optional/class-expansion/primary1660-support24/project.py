#!/usr/bin/env python3
"""Reconstruct the D(1297)=33 signed projection from its support-24 witnesses."""
import argparse
import base64
import hashlib
import itertools
import json
from pathlib import Path
import zlib

N = 3 ** 7
def add(a, b):
    digits = []
    for _ in range(7):
        a, x = divmod(a, 3)
        b, y = divmod(b, 3)
        digits.append((x + y) % 3)
    return sum(x * 3**i for i, x in enumerate(digits))

opp = [add(v, v) for v in range(N)]
rep = [min(v, opp[v]) for v in range(N)]
def direction(a, b):
    return rep[add(a, opp[b])]

def project(corpus, raw):
    assert (corpus["specimen"], corpus["condition"], corpus["primary"], corpus["support"]) == (323, [1297, 33], 1660, 24)
    assert len(raw) == 597872 and hashlib.sha256(raw).hexdigest() == corpus["source_signed_sha256"]
    rows = corpus["records"]
    assert len(rows) == len({r["id"] for r in rows}) == 226
    keep = [r for r in rows if r["status"] == "unclassified"]
    assert len(keep) == 119 and all(r["status"] in {"unclassified", "excluded_join", "excluded_intersection"} for r in rows)
    cells = {tuple(pair) for r in keep for pair in r["table"]}
    # The original Bose triple on support 24 is [245,27,9].
    points = [245, 27, 9]
    total = add(points[0], add(*points[1:]))
    compulsory = {rep[total], *(direction(a, b) for a, b in itertools.combinations(points, 2))}
    assert compulsory == {45, 263, 281, 299}
    # Every possible support-24 host contains all four marked directions, with
    # a nonzero signed value even at 281. Any host of another long orbit
    # meeting this mark coincides with it by uniqueness at a nonshort direction.
    assert all(all(dict(r["table"]).get(d, 0) != 0 for d in compulsory) for r in rows)
    all_rep = set(rep) - {0}
    # Enumerate the 2-spaces by their complete vector span. This is independent
    # of the union-of-four-canonical-axis formula in the discovery code.
    lines = set()
    for u in compulsory:
        for v in all_rep - {u}:
            line = frozenset(rep[add(i, j)] for i in (0, u, opp[u]) for j in (0, v, opp[v])) - {0}
            assert len(line) == 4
            lines.add(line)
    assert len(lines) == 1453
    updated = bytearray(raw)
    delta = []
    for line in sorted(tuple(sorted(L)) for L in lines):
        for hole in line:
            axes = sorted(set(line) - {hole})
            for sign in (hole, opp[hole]):
                if any((d, sign) in cells for d in axes):
                    continue
                fresh = 0
                for d in axes:
                    byte, bit = divmod(d*N + sign, 8)
                    if not updated[byte] >> bit & 1:
                        updated[byte] |= 1 << bit
                        fresh += 1
                if fresh:
                    delta.append([axes[0], sign, fresh])
    evidence = corpus["signed_inference"]
    assert delta == evidence["representatives"]
    assert all(n == 3 for d, t, n in delta)
    assert sum(b.bit_count() for b in updated) == evidence["forbidden_cells"]
    assert hashlib.sha256(updated).hexdigest() == evidence["sha256"]
    assert sorted(compulsory) == evidence["mark"] and len(cells) == evidence["possible_native_cells"]
    return {"rows": len(rows), "remaining": len(keep), "remaining_native_cells": len(cells), "new_long_orbits": len(delta),
            "added_signed_cells": sum(s for d, t, s in delta), "signed_cells": sum(b.bit_count() for b in updated),
            "sha256": hashlib.sha256(updated).hexdigest()}

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("baseline", type=Path)
    args = parser.parse_args()
    corpus = json.loads(args.corpus.read_bytes())
    source = json.loads(args.baseline.read_bytes())
    if "snapshot" in source:
        source = source["snapshot"]
    data = zlib.decompress(base64.b64decode(source["zlib_base64"], validate=True))
    print(json.dumps(project(corpus, data), sort_keys=True))
