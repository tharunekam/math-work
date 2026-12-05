#!/usr/bin/env python3
"""Classify PARI ECPP row sizes for the elementary bound #E(F_p) <= 2p+1.

Usage: python3 classify_ecpp.py CERT [--sha256 RAW_SHA256] [--target N]
CERT is a raw or gzip-compressed decimal PARI ECPP vector. Its uncompressed
SHA-256 is reported. This checks the integer links, not the curve arithmetic
or primality. Run PARI primecertisvalid independently for complete ECPP replay.
"""
import argparse
import gzip
import hashlib
import json
from fractions import Fraction
from pathlib import Path

def fail(msg):
    raise ValueError(msg)

def classify(raw, target=None):
    rows = json.loads(raw)
    if not isinstance(rows, list) or not rows:
        fail("expected a nonempty PARI ECPP row vector")
    previous_q = None
    minimum = None
    failures = []
    for i, row in enumerate(rows, 1):
        if not isinstance(row, list) or len(row) != 5:
            fail(f"row {i}: expected [n,t,s,a,[x,y]]")
        n, t, s, a, point = row
        if not isinstance(point, list) or len(point) != 2:
            fail(f"row {i}: expected two point coordinates")
        if any(type(x) is not int for x in (n, t, s, a, *point)):
            fail(f"row {i}: noninteger PARI field")
        if n < 2 or s < 1 or (previous_q is not None and n != previous_q):
            fail(f"row {i}: invalid parent, child link, or cofactor")
        if i == 1 and target is not None and n != target:
            fail("certificate root differs from requested target")
        q, rem = divmod(n + 1 - t, s)
        if rem or not 1 < q < n:
            fail(f"row {i}: invalid child quotient")
        # Since q >= 2, comparison of squares is equivalent to q > 2 sqrt(n) + 1.
        ratio = Fraction((q - 1) ** 2, 4 * n)
        if ratio <= 1:
            failures.append(i)
        if minimum is None or ratio < minimum[0]:
            minimum = (ratio, i, n, q)
        previous_q = q
    if previous_q >= (1 << 64):
        fail("terminal child is not in PARI's under-2^64 base range")
    ratio, i, n, q = minimum
    return {
        "sha256_raw": hashlib.sha256(raw).hexdigest(),
        "raw_bytes": len(raw),
        "elliptic_rows": len(rows),
        "root_bits": rows[0][0].bit_length(),
        "leaf": str(previous_q),
        "leaf_bits": previous_q.bit_length(),
        "failed_rows_one_based": failures,
        "weakest_row_one_based": i,
        "weakest_n": str(n),
        "weakest_q": str(q),
        "minimum_squared_ratio_floor": ratio.numerator // ratio.denominator,
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cert", type=Path)
    parser.add_argument("--sha256", help="expected SHA-256 of uncompressed bytes")
    parser.add_argument("--target", type=int, help="bind certificate to this integer")
    args = parser.parse_args()
    raw = args.cert.read_bytes()
    if raw.startswith(b"\x1f\x8b"):
        raw = gzip.decompress(raw)
    result = classify(raw, args.target)
    if args.sha256 and result["sha256_raw"] != args.sha256.lower():
        fail("wrong uncompressed SHA-256")
    print(json.dumps(result, indent=2))
    if result["failed_rows_one_based"]:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
