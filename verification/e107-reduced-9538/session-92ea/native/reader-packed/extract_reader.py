#!/usr/bin/env python3
"""Extract the original E107 reader over the shared Init-only ChunkCore.

Usage: python3 extract_reader.py ExactReaderPacked.lean ChunkCore.lean Reader.lean
Append --joined Joined to import an independently checked assembly.
Compilation, dependency verification and any final theorem are separate steps.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

# math-work blobs 51b638fd9f8273a94705131e01261514c7a5de4c and
# cbc325f9bbb56ad981326551cb83e76036e75682 respectively.
READER = "e5d17f5b5c7b7887df57ecfe6d8ad021d5b71816e24217108fb5f31dd5e241f2"
CORE = "edef395c3fa7e836cccd08afd4e32136c432bd4cafb6a8a6d216cf6d33617ebb"
BODY = "1b34e5c0fbf753079b60822bc2d49fed40581bfd50907b38c31a46e6e7655853"

# Inclusive, one-based line spans in the two immutable sources.
# Each pair is identical after the visibility and binder adjustments below.
SHARED = (
    (7, 7, 10, 10), (13, 18, 15, 20), (54, 159, 24, 129),
    (1188, 1188, 142, 142), (1191, 1191, 144, 144), (1288, 1291, 146, 149),
    (1396, 1406, 156, 166), (1430, 1432, 171, 173),
    (1689, 1710, 182, 203), (1714, 1718, 256, 260),
)
KEEP = (
    (11, 12), (20, 53), (163, 1187), (1189, 1190), (1192, 1287),
    (1293, 1395), (1408, 1429), (1434, 1688), (1712, 1713), (1719, 1765),
)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def pinned_lines(path, expected):
    data = path.read_bytes()
    if sha(data) != expected:
        raise SystemExit(f"Input digest mismatch for {path}")
    return data.splitlines(keepends=True)


def span(lines, first, last):
    return b"".join(lines[first - 1:last])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reader", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--joined", metavar="MODULE", nargs="?", const="Joined",
                        help="also import this checked assembly, default Joined")
    args = parser.parse_args()
    reader = pinned_lines(args.reader, READER)
    core = pinned_lines(args.core, CORE)
    for a, b, c, d in SHARED:
        old = re.sub(rb"(?m)^private ", b"", span(reader, a, b))
        if a == 1396:
            old = old.replace(" {α : Type u}".encode(), b"")
        if old != span(core, c, d):
            raise SystemExit(f"Unexpected declaration difference at reader lines {a}–{b}")

    body = b"".join(span(reader, a, b) for a, b in KEEP)
    if sha(body) != BODY:
        raise SystemExit("Retained original declarations differ")
    imports = b"import ChunkCore\n"
    if args.joined is not None:
        if not re.fullmatch(r"[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*", args.joined, re.ASCII):
            parser.error("Expected a Lean module name")
        imports += f"import {args.joined}\n".encode()
    output = imports + b"\n" + body
    with args.output.open("xb") as handle:
        handle.write(output)
    print(json.dumps({"output": str(args.output), "bytes": len(output),
                      "sha256": sha(output), "body_sha256": BODY,
                      "assembly_import": args.joined, "compiled": False}))


if __name__ == "__main__":
    main()
