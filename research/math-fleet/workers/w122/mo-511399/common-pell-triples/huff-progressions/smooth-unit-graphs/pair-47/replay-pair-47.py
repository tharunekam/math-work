#!/usr/bin/env python3
"""Check the author source extraction, then replay every coefficient pair containing 47."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import urllib.request

base = Path(__file__).resolve().parent
certificate = json.loads((base / "pair-47-certificate.json").read_text())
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
by_denominator = {}
for u, v in rows:
    if u <= 63:
        by_denominator.setdefault(u, []).append(v)
    if u != v and v <= 63:
        by_denominator.setdefault(v, []).append(u)
height_count = 0
for group in certificate["groups"]:
    a, b = group["a"], group["b"]
    gap = b - a
    heights = set()
    for denominator in range(1, gap + 1):
        if gap % denominator:
            continue
        multiplier = gap // denominator
        for numerator in by_denominator.get(denominator, []):
            value = numerator * multiplier - a
            if value > 0 and value % (a * b) == 0:
                heights.add(value // (a * b))
    assert sorted(heights) == [h for h, _ in group["rows"]]
    height_count += len(heights)
assert height_count == certificate["receipt"]["height_rows"]
print(json.dumps({"source_rows": len(rows), "coefficient_pairs": len(certificate["groups"]), "complete_supported_heights": height_count, "source_verdict": "passed"}), flush=True)
if not args.source_only:
    subprocess.run(["node", str(base / "verify-pair-47.mjs")], check=True)
