#!/usr/bin/env python3
"""Reconstruct exact diagnostic sources from the checked-in V2 base and local patches."""
import argparse
import hashlib
import json
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("version", type=int, choices=range(4, 10))
parser.add_argument("output", type=Path)
args = parser.parse_args()
here = Path(__file__).resolve().parent
src = (here / "sym_domains_v2.cpp").read_text()
assert hashlib.sha256(src.encode()).hexdigest() == "1e41167e8f3392ae0cf0a5b2c192dee17285a4b7dc61fb4a4035c83a13abd4f2"
current = 2
for patch in json.loads((here / "transport-patches.json").read_text()):
    assert patch["base"] == current
    pos = patch["start"]
    src = src[:pos] + patch["insert"] + src[pos + patch["remove"]:]
    digest = hashlib.sha256(src.encode()).hexdigest()
    assert digest == patch["source_sha256"], (patch["version"], digest)
    current = patch["version"]
    if current == args.version:
        break
assert current == args.version
args.output.write_text(src)
print(f"{digest}  {args.output}")
