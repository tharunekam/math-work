"""
Paired, source-pinned census of the full 25-digit triangular input layer.

In wide.cpp the high part of m is below 10^17 and fits in uint64_t.
In independent.cc the high part is below 10^10. Both accumulate m, D(m),
and the square discriminant in a representation sufficient for this range.
The approximate roots are corrected by exact 128-bit products.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path

from scan import INDEPENDENT, WIDE, build, digest_lines, scan, witness

SHARDS = 112
CHUNK_SIZE = 250_000_000
KNOWN_INDEX = 1_289_788_782_087
KNOWN_PAIR = [
    KNOWN_INDEX, 831777551199378280428828,
    324346124011, 52600204080641668426066,
]


def triangle(n):
    return n * (n + 1) // 2


def last_index_below(limit):
    return (math.isqrt(8 * (limit - 1) + 1) - 1) // 2


FIRST = last_index_below(10**24) + 1
LAST = last_index_below(10**25)
assert (FIRST, LAST) == (1414213562373, 4472135954999)
assert triangle(FIRST - 1) < 10**24 <= triangle(FIRST)
assert triangle(LAST) < 10**25 <= triangle(LAST + 1)


def bounds(shard):
    if not 0 <= shard < SHARDS:
        raise ValueError(f"invalid shard {shard}")
    length = LAST - FIRST + 1
    return (FIRST + shard * length // SHARDS,
            FIRST + (shard + 1) * length // SHARDS - 1)


def check_controls(work):
    if witness(KNOWN_INDEX) != KNOWN_PAIR:
        raise ValueError("24-digit arithmetic control failed")
    high = scan(work, KNOWN_INDEX, KNOWN_INDEX)
    if high["hits"] != [KNOWN_PAIR]:
        raise ValueError("positive control failed")
    windows = [(20000, 20512), (FIRST - 256, FIRST + 255),
               (LAST - 511, LAST)]
    for lo, hi in windows:
        expected = [row for n in range(lo, hi + 1)
                    if (row := witness(n)) is not None]
        if scan(work, lo, hi)["hits"] != expected:
            raise ValueError(f"detector mismatch on [{lo}, {hi}]")


def write_receipt(path, receipt):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(receipt, indent=2) + "\n")
    temp.replace(path)


def run_shard(index, work, output):
    first, last = bounds(index)
    pins = build(work, LAST)
    check_controls(work)
    receipt = {
        "source_commit": os.environ["GITHUB_SHA"],
        "shard": index, "scope": [first, last],
        "source_pins": pins, "positive_control": KNOWN_PAIR,
        "chunks": [], "complete": False,
    }
    write_receipt(output, receipt)
    for lo in range(first, last + 1, CHUNK_SIZE):
        hi = min(last, lo + CHUNK_SIZE - 1)
        result = scan(work, lo, hi)
        receipt["chunks"].append(result)
        write_receipt(output, receipt)
        print(f"{lo}..{hi}: {len(result['hits'])} hits", flush=True)
    receipt["complete"] = True
    write_receipt(output, receipt)


def collect(directory, output):
    expected_commit = os.environ["GITHUB_SHA"]
    hits, shards = [], []
    for index in range(SHARDS):
        path, = directory.rglob(f"shard-{index}.json")
        raw = path.read_bytes()
        receipt = json.loads(raw)
        first, last = bounds(index)
        assert receipt["complete"] and receipt["source_commit"] == expected_commit
        assert receipt["shard"] == index and receipt["scope"] == [first, last]
        assert receipt["positive_control"] == KNOWN_PAIR
        assert receipt["source_pins"]["wide"]["source_git_blob"] == WIDE
        assert receipt["source_pins"]["independent"]["source_git_blob"] == INDEPENDENT
        lo = first
        for part in receipt["chunks"]:
            hi = min(lo + CHUNK_SIZE - 1, last)
            assert part["lo"] == lo and part["hi"] == hi and part["indices"] == hi - lo + 1
            rows = part["hits"]
            assert all(lo <= row[0] <= hi and witness(row[0]) == row for row in rows)
            assert [row[0] for row in rows] == sorted({row[0] for row in rows})
            for name, columns, stop in [("wide", [0, 1, 2, 3], hi),
                                         ("independent", [0, 2], hi + 1)]:
                transcript = "".join(" ".join(str(row[i]) for i in columns) + "\n" for row in rows)
                assert part[name]["exit"] == 0
                assert part[name]["command"][1:] == [str(lo), str(stop)]
                assert part[name]["stdout_sha256"] == digest_lines(transcript)
            hits.extend(rows)
            lo = hi + 1
        assert lo == last + 1
        shards.append({"shard": index, "scope": [first, last],
                       "chunks": len(receipt["chunks"]),
                       "receipt_sha256": hashlib.sha256(raw).hexdigest()})
    assert all(a["scope"][1] + 1 == b["scope"][0] for a, b in zip(shards, shards[1:]))
    assert shards[0]["scope"][0] == FIRST and shards[-1]["scope"][1] == LAST
    # Decimal strings preserve the witnesses in JSON consumers limited to 53 bits.
    write_receipt(output, {"source_commit": expected_commit, "digits": 25,
                           "first": FIRST, "last": LAST, "indices": LAST - FIRST + 1,
                           "hits": [[str(x) for x in row] for row in hits], "shards": shards})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    probe = actions.add_parser("controls")
    probe.add_argument("work", type=Path)
    shard = actions.add_parser("shard")
    shard.add_argument("index", type=int)
    shard.add_argument("work", type=Path)
    shard.add_argument("output", type=Path)
    join = actions.add_parser("collect")
    join.add_argument("directory", type=Path)
    join.add_argument("output", type=Path)
    args = parser.parse_args()
    if args.action == "controls":
        build(args.work, LAST)
        check_controls(args.work)
        print(json.dumps({"shard": list(range(SHARDS))}))
    elif args.action == "shard":
        run_shard(args.index, args.work, args.output)
    else:
        collect(args.directory, args.output)


if __name__ == "__main__":
    main()
