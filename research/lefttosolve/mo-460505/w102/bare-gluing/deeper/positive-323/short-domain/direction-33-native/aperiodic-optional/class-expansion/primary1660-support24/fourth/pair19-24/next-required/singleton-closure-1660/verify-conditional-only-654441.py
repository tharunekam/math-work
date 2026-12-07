"""Rebuild and compare the signed companions under D(1297)=33 on specimen 323.

Run from a W102 checkout. An optional positional path receives the strictly sorted
canonical representatives, serialized as little-endian uint32 values.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import struct
import zlib


HERE = Path(__file__).resolve().parent
BASE = HERE.parent
N = 2187


def read(path):
    return json.loads(path.read_bytes())


def digest(value):
    return hashlib.sha256(value).hexdigest()


def varints(data):
    delta = shift = 0
    for byte in data:
        delta |= (byte & 127) << shift
        if byte < 128:
            yield delta
            delta = shift = 0
        else:
            shift += 7
            assert shift <= 28
    assert shift == 0


def coordinates(a, b):
    place = 1
    total = 0
    while a or b:
        total += place * ((a % 3 + b % 3) % 3)
        a //= 3
        b //= 3
        place *= 3
    return total


LOW = [[coordinates(i, j) for j in range(81)] for i in range(81)]


def add(a, b):
    return LOW[a % 81][b % 81] + 81 * LOW[a // 81][b // 81]


opposite = [add(i, i) for i in range(N)]
representative = [min(i, a) for i, a in enumerate(opposite)]


def arms(d, t):
    return {d, representative[add(d, t)], representative[add(d, opposite[t])]}


def marked(mask, key):
    return bool(mask[key // 8] & (1 << (key % 8)))


def mark(mask, key):
    d, t = divmod(key, N)
    for a in arms(d, t):
        k = a * N + t
        mask[k // 8] |= 1 << (k % 8)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    info = read(HERE / "conditional-only-versus-654441.json")
    frozen = read(HERE / "input-signed.json")
    conditional = bytearray(base64.b64decode(frozen["raw_base64"], validate=True))
    summary = read(HERE / "complete.json")
    k = 0
    for delta in varints(base64.b64decode(summary["key_differences_b64"], validate=True)):
        k += delta
        mark(conditional, k)
    assert digest(conditional) == summary["result_sha256"]
    for w in [122, 123, 169, 125, 167, 110, 158]:
        for family in read(BASE / f"world-{w}-complete.json")["projection"]["fresh"]:
            mark(conditional, family["least_axis"] * N + family["sum"])
    projection = read(HERE / "projection-580.json")
    assert digest(conditional) == projection["before_sha256"]
    for wave in projection["rounds"]:
        for k, _, _ in wave["added_obstructions"]:
            mark(conditional, k)
    assert digest(conditional) == info["conditional_raw_sha256"]
    assert sum(x.bit_count() for x in conditional) == 1621075
    absolute = read(Path(frozen["search_source"]).parent / "translated-singletons/absolute-654441.json")
    bare = zlib.decompress(base64.b64decode(absolute["bitmask_zlib_base64"], validate=True))
    assert len(conditional) == len(bare) == 597872
    assert digest(bare) == info["unconditional_raw_sha256"]
    assert sum(x.bit_count() for x in bare) == 654441
    packed = base64.b64decode(info["conditional_only_companions"], validate=True)
    assert digest(packed) == info["encoded_sha256"]
    claimed = iter(varints(packed))
    last = shorts = longs = 0
    canonical = bytearray()
    for d in range(1, N):
        if representative[d] != d:
            continue
        for t in range(N):
            if t and representative[t] == d:
                continue
            directions = arms(d, t)
            if min(directions) != d:
                continue
            c = d * N + t
            q = {marked(conditional, a * N + t) for a in directions}
            b = {marked(bare, a * N + t) for a in directions}
            assert len(q) == len(b) == 1
            if True not in q or True in b:
                continue
            last += next(claimed)
            assert last == c
            canonical += struct.pack("<I", c)
            if t:
                longs += 1
            else:
                shorts += 1
    assert next(claimed, None) is None
    assert (shorts, longs) == (info["shorts"], info["longs"]) == (241, 322346)
    if args.output:
        with args.output.open("xb") as stream:
            stream.write(canonical)
    print(json.dumps({"companions": len(canonical) // 4, "shorts": shorts, "longs": longs,
                      "raw_u32_sha256": digest(canonical)}))


if __name__ == "__main__":
    main()
