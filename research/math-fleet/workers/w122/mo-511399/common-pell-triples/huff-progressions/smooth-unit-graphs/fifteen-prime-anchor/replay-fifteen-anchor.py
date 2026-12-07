#!/usr/bin/env python3
"""Check the author source extraction, then replay the complete anchored Pell cover."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import urllib.request

base = Path(__file__).resolve().parent
certificate = json.loads((base / "fifteen-prime-anchor-certificate.json").read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--source", type=Path, help="Local copy of the pinned author source")
parser.add_argument("--source-only", action="store_true")
args = parser.parse_args()
source = certificate["source"]
if args.source:
    raw = args.source.read_bytes()
else:
    url = "https://raw.githubusercontent.com/" + source["repository"] + "/" + source["commit"] + "/" + source["path"]
    with urllib.request.urlopen(url, timeout=180) as response:
        raw = response.read()
blob = b"blob " + str(len(raw)).encode() + b"\0" + raw
assert hashlib.sha1(blob).hexdigest() == source["blob_sha1"]
rows = []
for line in raw.decode().splitlines():
    if line.startswith("#") or not line.strip():
        continue
    match = re.fullmatch(r"\d+: (\d+) \+ (\d+) = (\d+) \([^)]+\)", line.strip())
    assert match, line
    a, b, c = map(int, match.groups())
    assert 0 < a <= b and a + b == c and math.gcd(a, b) == 1
    value = a * b * c
    for prime in certificate["primes"]:
        while value % prime == 0:
            value //= prime
    assert value == 1
    rows.append((a, b))
assert len(rows) == len(set(rows)) == source["rows"]
normalized = "".join(f"{a} {b}\n" for a, b in rows).encode()
assert hashlib.sha256(normalized).hexdigest() == source["normalized_sha256"]
heights = sorted((b - 1) // 2 for a, b in rows if a == 1 and b > 1 and b % 2)
assert heights == [h for h, _ in certificate["heights"]]
print(json.dumps({"source_rows": len(rows), "complete_supported_heights": len(heights), "source_verdict": "passed"}), flush=True)
if not args.source_only:
    subprocess.run(["node", str(base / "verify-fifteen-anchor.mjs")], check=True)
