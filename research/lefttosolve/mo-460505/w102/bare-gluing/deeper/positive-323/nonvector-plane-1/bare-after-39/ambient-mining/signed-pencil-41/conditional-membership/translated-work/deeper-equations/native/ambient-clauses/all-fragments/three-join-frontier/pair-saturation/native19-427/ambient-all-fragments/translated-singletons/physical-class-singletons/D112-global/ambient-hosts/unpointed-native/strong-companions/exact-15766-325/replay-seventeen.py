"""Check every excluded native marking against the original physical catalogue.

Usage: python3 replay-seventeen.py exact_dir binary geometry constraints signed
The C++ binary is compiled from verify-cover.cpp using -std=c++20.
"""
import base64
import hashlib
import json
import subprocess
import sys
import zlib
from pathlib import Path

root, verifier, geometry, constraints, signed = map(Path, sys.argv[1:6])
coverage = json.loads((root / "coverage-after-17.json").read_bytes())
cases = coverage["all_certified_group45_cases"]
assert len(cases) == len(set(r["id"] for r in cases)) == 17
assert [hashlib.sha256(p.read_bytes()).hexdigest() for p in (geometry, constraints, signed)] == [
    "fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7",
    "c1e8e7866f1ca67dbf7b755ce9609f2225f5352e35f40ffe615776783694190d",
    "42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36",
]
rows = []
for case in cases:
    i = case["id"]
    m = json.loads((root / "proofs" / str(i) / "complete.json").read_bytes())
    if "preorder_zlib_base64" in m:
        stream = base64.b64decode(m["preorder_zlib_base64"])
    else:
        pieces = []
        for p in m["preorder_zlib_chunks"]:
            part = base64.b64decode((root / p["path"]).read_bytes())
            assert len(part) == p["bytes"]
            assert hashlib.sha256(part).hexdigest() == p["sha256"]
            pieces.append(part)
        stream = b"".join(pieces)
    assert hashlib.sha256(stream).hexdigest() == m["preorder_zlib_sha256"]
    raw = zlib.decompress(stream)
    assert len(raw) == case["nodes"]
    assert hashlib.sha256(raw).hexdigest() == case["preorder_raw_sha256"] == m["preorder_raw_sha256"]
    verdict = json.loads(subprocess.check_output(
        [verifier.resolve(), geometry, constraints, signed, "/dev/stdin", "1572", str(i)],
        input=raw,
    ))
    assert verdict["nodes"] == case["nodes"]
    assert verdict["empty_groups"] == case["empty_mandatory_domains"]
    rows.append(dict(id=i, **verdict))
    print(json.dumps(rows[-1], sort_keys=True), flush=True)
assert sum(r["nodes"] for r in rows) == coverage["sum_verified_nodes"]
assert sum(r["empty_groups"] for r in rows) == coverage["sum_empty_mandatory_domains"]
print("Replayed all 17 exclusions.")
