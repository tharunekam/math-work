#!/usr/bin/env python3
"""Check the exact original DIMACS source under endpoint reversal.

Coordinates in the input are one-based. Cell 279 is the virtual red endpoint.
The two new boundary clauses are followed by the 139 left endpoint clauses.
"""

import argparse
import hashlib
import json
from pathlib import Path


ORIGINAL_SHA256 = "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"


def read_original(path):
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != ORIGINAL_SHA256:
        raise ValueError("different original CNF")
    rows = []
    for line in raw.decode("ascii").splitlines():
        if line.startswith(("c", "p")) or not line.strip():
            continue
        fields = [int(v) for v in line.split()]
        if fields.pop() != 0:
            raise ValueError("missing DIMACS terminator")
        rows.append(tuple(fields))
    assert len(rows) == 21602
    return rows


def check_hints(db, row, hints):
    assigned = {-x for x in row}
    for index, number in enumerate(hints):
        source = db[number - 1]
        assert all(x not in assigned for x in source)
        remaining = [x for x in source if -x not in assigned]
        if not remaining:
            assert index == len(hints) - 1
            return
        assert len(remaining) == 1
        assigned.add(remaining[0])
    raise ValueError("missing terminal conflict")


def verify(original):
    pairs = []
    for d in range(1, 140):
        pair = [-(1 + d), -(1 + 2 * d)]
        pairs.append(tuple(x for x in pair if x != -279))
    db = original + [(-2,), (-3,)] + pairs
    lookup = {tuple(sorted(row)): i + 1 for i, row in enumerate(db)}
    counts = dict(taut=0, original=0, boundary=0, left=0, tail=0)
    for number, row in enumerate(original, start=1):
        image = [(1 if x > 0 else -1) * (280 - abs(x)) for x in row]
        if 279 in image:
            counts["taut"] += 1
            continue
        image = tuple(x for x in image if x != -279)
        direct = lookup.get(tuple(sorted(image)))
        if direct is not None:
            hints = [direct]
            category = "original" if direct <= 21602 else "boundary" if direct <= 21604 else "left"
        else:
            assert number == 21602
            hints = [21603, 21604, 19184]
            category = "tail"
        check_hints(db, image, hints)
        counts[category] += 1
    assert counts == dict(taut=17, original=21443, boundary=2, left=139, tail=1)
    for d, required in enumerate(pairs, start=1):
        original_endpoint_clause = original[21459 + d]
        image = [-(280 - abs(x)) for x in original_endpoint_clause]
        assert tuple(sorted(x for x in image if x != -279)) == tuple(sorted(required))
    assert original[21599] == (-278,) and original[21600] == (-277,)
    redundant = {1: 21603, 2: 21604, 138: 21601}
    for d, hint in redundant.items():
        check_hints(db, pairs[d - 1], [hint])
    return {"original_sha256": ORIGINAL_SHA256, "counts": counts,
            "redundant_left_pairs": redundant, "remaining_left_pairs": 136}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("original", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(read_original(args.original)), sort_keys=True))
