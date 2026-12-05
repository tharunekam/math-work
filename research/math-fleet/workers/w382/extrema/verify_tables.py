"""Independently replay the integer certificates for both extremizers of [0,45)."""
import argparse
from collections import Counter
import gzip
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

WIDTH = 45
BASE = 1 << 32
MASKS = (31804531573431, 32608170874599)
BANK = ((4, 3), (12, 8), (18, 11), (24, 14), (30, 18), (32, 18))


def expected_prefix(number):
    bits = [(0, 0)] if number < 32 else [(0, 1), (1, int(number >= 64))]
    return bits + [(i, (number >> j) & 1) for j, i in enumerate((7, 18, 30, 39, 11))]


def verify(archive):
    rows = []
    progressions = []
    for width, cap in BANK:
        for delta in range(1, (WIDTH - 1) // (width - 1) + 1):
            for first in range(WIDTH - (width - 1) * delta):
                sites = [first + j * delta for j in range(width)]
                rows.append((sum(BASE**j for j in sites), cap))
                if width == 4:
                    progressions.append(sum(1 << j for j in sites))
    for mask in MASKS:
        assert mask.bit_count() == 24 and mask < (1 << WIDTH)
        assert not any(mask & ap == ap for ap in progressions)

    counts = []
    seen_exceptions = []
    with ZipFile(archive) as data:
        for number in range(96):
            node = json.loads(gzip.decompress(data.read(f"cube-{number:02d}.json.gz")))
            assert node["cube"] == number
            assert list(map(tuple, node["fixed"])) == expected_prefix(number)
            totals = Counter()

            def replay(term, yes, no):
                kind, *args = term
                totals[kind] += 1
                if kind == "s":
                    i, on, off = args
                    assert 0 <= i < WIDTH and not ((yes | no) >> i) & 1
                    replay(on, yes | (1 << i), no)
                    replay(off, yes, no | (1 << i))
                    return
                if kind == "e":
                    j, = args
                    possible = 0
                    for i in range(WIDTH):
                        attempt = yes | (1 << i)
                        if not no & (1 << i) and not any(attempt & r == r for r in progressions):
                            possible |= 1 << i
                    assert 0 <= j < len(MASKS) and possible == MASKS[j]
                    seen_exceptions.append(j)
                    return
                if kind == "c":
                    index, = args
                    den, weights = 0, [(index, 1)]
                else:
                    assert kind == "l"
                    den, weights = args
                    assert den > 0
                weighted = cost = total_weight = 0
                for index, weight in weights:
                    assert 0 <= index < len(rows) and weight > 0
                    digits, cap = rows[index]
                    weighted += digits * weight
                    cost += cap * weight
                    total_weight += weight
                assert total_weight < BASE
                # Sum of row costs bounds the weighted count. Optional sites
                # with insufficient weight cost slack. Selected sites with a
                # weight above den are compulsory and return that excess.
                for i in range(WIDTH):
                    coefficient = weighted & (BASE - 1)
                    weighted >>= 32
                    if not no >> i & 1:
                        cost += max(0, den - coefficient)
                    if yes >> i & 1:
                        cost -= max(0, coefficient - den)
                assert weighted == 0 and cost < 24 * den
                totals["row_occurrences"] += len(weights)

            replay(node["tree"], sum(1 << i for i, v in node["fixed"] if v),
                   sum(1 << i for i, v in node["fixed"] if not v))
            assert totals["s"] + 1 == totals["c"] + totals["e"] + totals["l"]
            counts.append(totals)
    assert sorted(seen_exceptions) == [0, 1]
    totals = sum(counts, Counter())
    # Assign entire independent cubes to jobs, balancing checked leaves.
    lanes = [[] for _ in range(12)]
    sizes = [0] * len(lanes)
    for i in sorted(range(96), key=lambda k: (-counts[k]["s"], k)):
        lane = min(range(len(lanes)), key=lambda j: (sizes[j], j))
        lanes[lane].append(i)
        sizes[lane] += counts[i]["s"] + 1
    return {"archive_sha256": sha256(archive.read_bytes()).hexdigest(), "width": WIDTH,
            "extremal_masks": list(MASKS), "cubes": 96, "leaves": totals["s"] + 96,
            "splits": totals["s"], "contradiction_leaves": totals["c"],
            "dual_leaves": totals["l"], "exception_leaves": totals["e"],
            "row_occurrences": totals["row_occurrences"], "groups": [sorted(g) for g in lanes],
            "leaves_per_group": sizes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.archive), indent=2))
