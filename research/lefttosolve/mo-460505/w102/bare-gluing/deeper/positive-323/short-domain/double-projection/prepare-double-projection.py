"""Restore the verified post-Horn class map and conditional physical flags."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import struct
import zlib

import numpy as np

F, N = 3481, 2187
FLAG_HASH = {
    1857: "3c7f88b31be9584e871336e36e1127bdea042e7dfa35ea1968d0ba1fa31cff30",
    1861: "12bf06ccbd2db814dd29575c1b8660ad047d79454fb694ecf09b554985cbf5d7",
}


def decode(encoded):
    return zlib.decompress(base64.b64decode(encoded))


def records(encoded):
    return (list(map(int, line.split())) for line in decode(encoded).splitlines())


def read_json(path):
    return json.loads(path.read_bytes())


def write_rows(path, rows):
    path.write_text("".join(f"{d} {s}\n" for d, s in rows))


def restore(checked, data, out, model):
    joined = next(x for x in read_json(data/"signed1834-mandatory-join-saturation.json")["models"] if x["template"] == model)
    horn = next(x for x in read_json(data/"signed1834-saturated-affine-horn.json")["models"] if x["template"] == model)
    groups = np.fromfile(checked/f"groups45-{model}.bin", dtype="<u4")
    assert groups.size == F*N and hashlib.sha256(groups).hexdigest() == joined["initial_groups_sha256"]
    physical = np.fromfile(checked/f"signed1834-{model}-45-flags.bin", dtype="u1")
    states = np.zeros(F*N, dtype="u1")
    np.bitwise_or.at(states, groups, physical)
    del physical
    # All class labels are canonical minimum physical indices.
    parent = np.arange(F*N, dtype="<u4")

    def root(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for f, x, d, y, z in records(joined["primitive_merges_zlib_base64"]):
        a, b = sorted((root(groups[f*N+y]), root(groups[f*N+z])))
        assert a < b
        parent[b] = a
        states[a] |= states[b]
    # Each nontrivial parent is a strict decrease. Flatten only changed nodes.
    occupied = np.flatnonzero(parent != np.arange(F*N, dtype="<u4"))
    for i in occupied:
        parent[i] = root(i)
    for i in range(0, groups.size, 250000):
        groups[i:i+250000] = parent[groups[i:i+250000]]
    del parent, occupied
    assert hashlib.sha256(groups).hexdigest() == joined["result_groups_sha256"]
    for q, *_ in records(horn["class_events"]["z"]):
        assert states[q] == 0
        states[q] = 2
    physical = states[groups]
    physical[2*N:3*N] = 0
    assert hashlib.sha256(physical).hexdigest() == FLAG_HASH[model]
    groups.tofile(out/f"classes-{model}.bin")
    physical.tofile(out/f"flags-{model}.bin")
    first = next(x for x in read_json(data/"vector-1297-rare-models.json") if x["template"] == model)
    write_rows(out/f"first-{model}.tsv", first["table"])


def main():
    p = argparse.ArgumentParser()
    p.add_argument("cold_checked", type=Path, help="replay-signed850-hosts.py output")
    p.add_argument("short_domain", type=Path)
    p.add_argument("out", type=Path)
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    for model in FLAG_HASH:
        restore(args.cold_checked, args.short_domain, args.out, model)
    info = read_json(args.short_domain/"signed850-complete-double-pencil.json")
    payload = decode(info["rows_zlib_base64"])
    assert hashlib.sha256(payload).hexdigest() == info["rows_sha256"]
    rows = json.loads(payload)
    multiplicity = {}
    for row in rows:
        multiplicity[row["t850"]] = multiplicity.get(row["t850"], 0) + 1
    uniques = []
    for i, reason in info["bounded_passes"]:
        row = rows[i]
        if multiplicity[row["t850"]] == 1:
            write_rows(args.out/f'second-{row["t850"]}.tsv', row["table"])
            uniques.append([row["t850"], row["prior"], row["template"], i])
    assert len(uniques) == 9
    (args.out/"nine.json").write_text(json.dumps(sorted(uniques)) + "\n")


if __name__ == "__main__":
    main()
