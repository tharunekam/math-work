"""Check a 476-site covering obstruction for every extension of a fixed prime-residue profile."""
import hashlib
import json
import math
import sys
import zlib
from pathlib import Path

WIDTH = 476
PRIMES = [p for p in range(2, 158) if all(p % q for q in range(2, math.isqrt(p) + 1))]


def verify(path):
    raw = zlib.decompress(path.read_bytes())
    record = json.loads(raw)
    label = path.name.removesuffix(".json.zlib")
    profile = [0, *map(int, label.split("-"))]
    if (record["length"], record["cutoff"], record["profile"]) != (WIDTH, 157, profile):
        raise ValueError("certificate domain differs from the filename")
    if len(profile) != 5 or any(not 0 <= r < p for p, r in zip(PRIMES, profile)):
        raise ValueError("invalid initial residue")
    stats = {"splits": 0, "leaves": 0, "least_margin": None, "weighted_sites": 0}

    def visit(node, fixed):
        depth = len(fixed)
        if "children" in node:
            prime = PRIMES[depth]
            if node["prime"] != prime or len(node["children"]) != prime:
                raise ValueError("residues at a split are incomplete")
            stats["splits"] += 1
            for r, child in enumerate(node["children"]):
                visit(child, [*fixed, r])
            return
        if node.get("type") != "weights":
            raise ValueError("unknown certificate node")
        weights = [0] * (WIDTH + 1)
        for n, w in node["sites"]:
            if type(n) is not int or not 1 <= n <= WIDTH or weights[n] or type(w) is not int or w <= 0:
                raise ValueError("invalid weighted position")
            if any(n % p == r for p, r in zip(PRIMES, fixed)):
                raise ValueError("weighted position covered by a fixed class")
            weights[n] = w
        total = sum(weights)
        capacity = 0
        for p in PRIMES[depth:]:
            capacity += max(sum(weights[r::p]) for r in range(p))
        margin = total - capacity
        if margin <= 0:
            raise ValueError("the residue classes could cover the weighted sites")
        stats["leaves"] += 1
        stats["weighted_sites"] += len(node["sites"])
        old = stats["least_margin"]
        stats["least_margin"] = margin if old is None else min(old, margin)

    visit(record["tree"], profile)
    return {"sha256_uncompressed": hashlib.sha256(raw).hexdigest(), "bytes_uncompressed": len(raw), **stats}


if __name__ == "__main__":
    folder = Path(__file__).parent / "certificates"
    paths = sorted(folder.glob("*.json.zlib"))
    if not paths:
        sys.exit("No certificate files in the certificates directory")
    print(json.dumps({p.name: verify(p) for p in paths}, indent=2, sort_keys=True))
