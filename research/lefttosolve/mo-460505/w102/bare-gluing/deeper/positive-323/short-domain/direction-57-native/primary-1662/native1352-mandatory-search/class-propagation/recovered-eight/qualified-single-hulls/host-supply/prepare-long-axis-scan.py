"""Rebuild the immutable cross-fragment signed hypotheses for specimen 323, host 7#1352."""
import argparse
import base64
import hashlib
import json
import struct
import zlib
from pathlib import Path

N = 2187

def add(x, y):
    return sum(((x // p + y // p) % 3) * p for p in (1, 3, 9, 27, 81, 243, 729))

def bit(data, i):
    return bool(data[i // 8] & (1 << (i % 8)))

def save(path, data):
    if path.exists():
        if data != path.read_bytes():
            raise ValueError(f"existing input differs at {path}")
    else:
        path.write_bytes(data)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("geometry", type=Path, help="directory containing known.tsv and all-native-meeting-lines.json")
    parser.add_argument("rows", type=Path, help="59984 original physical native rows, <BH26H> little-endian")
    parser.add_argument("destination", type=Path, help="directory containing native-physical/all-34.json")
    args = parser.parse_args()
    dest = args.destination
    short, long = dest / "global-short", dest / "global-long"
    short.mkdir(exist_ok=True, parents=True)
    long.mkdir(exist_ok=True, parents=True)
    catalogue = json.loads((args.geometry / "all-native-meeting-lines.json").read_bytes())["native_marks"]
    prior = json.loads((dest / "native-physical/all-34.json").read_bytes())
    mask = zlib.decompress(base64.b64decode(prior["bitmask_zlib_base64"]))
    roster = zlib.decompress(base64.b64decode(prior["native_zlib_base64"]))
    raw = args.rows.read_bytes()
    assert hashlib.sha256(mask).hexdigest() == "88cd77d42fa5a48d400867629fc9781ce8e092683c6f79ebb713523e934f0e74"
    assert hashlib.sha256(roster).hexdigest() == prior["native_sha256"] and sum(b.bit_count() for b in roster) == 16951
    assert hashlib.sha256(raw).hexdigest() == "1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    known = dict(tuple(map(int, line.split())) for line in (args.geometry / "known.tsv").read_text().splitlines())
    assert len(known) == 119
    neg = [add(x, x) for x in range(N)]
    rep = [min(x, neg[x]) for x in range(N)]
    roots = {m: set() for m in range(36) if m not in (7, 19)}
    for m, i, *cells in struct.iter_unpack("<BH26H", raw):
        if m not in roots or not bit(roster, m * 8192 + i):
            continue
        original = catalogue[str(m)]["original_signed_cells"]
        hole = rep[original[0][1]]
        assert {t for d, t in original} == {original[0][1]} and hole not in {d for d, t in original}
        d, t = hole, dict(zip(cells[::2], cells[1::2]))[hole]
        arms = {d, rep[add(d, t)], rep[add(d, neg[t])]}
        assert t and len(arms) == 3 and all(a not in known and not bit(mask, a*N+t) for a in arms)
        roots[m].add(min(arms) * N + t)
    ordered = {m: sorted(keys) for m, keys in roots.items()}
    assert sum(map(len, ordered.values())) == len(set.union(*roots.values())) == 6695
    short_keys = [d*N for d in range(1,N) if rep[d] == d and d not in known and not bit(mask,d*N)]
    assert len(short_keys) == 699
    lines = lambda values: "".join(f"{key}\n" for key in values).encode()
    save(short / "roots.txt", lines(short_keys))
    save(short / "input.bin", mask)
    for m, keys in ordered.items():
        save(long / f"mark-{m:02}.txt", lines(keys))
    path = long / "all-hole-roots.json"
    if path.exists():
        assert json.loads(path.read_bytes()) == {str(m):k for m,k in ordered.items()}
    else:
        save(path, (json.dumps(ordered,separators=(",",":"))+"\n").encode())
    print("Verified 699 short hypotheses and 6695 disjoint long hypotheses on 34 native supports.")

if __name__ == "__main__":
    main()
