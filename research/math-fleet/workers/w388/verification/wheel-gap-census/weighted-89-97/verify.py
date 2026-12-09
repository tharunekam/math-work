"""Exact finite covering bounds at the 24th and 25th primes.

Run with python3 verify.py. Only the standard library is needed.
"""
import hashlib
import itertools
import json
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def verify(certificate):
    cutoff = certificate["cutoff"]
    odd_primes = [n for n in range(3, cutoff + 1, 2)
                  if all(n % d for d in range(2, isqrt(n) + 1))]
    assert odd_primes == certificate["primes"]
    labels = certificate["labels"]
    assert [p for p, r in labels] == [2] + odd_primes
    assert all(0 <= r < p for p, r in labels)
    width = certificate["width"]
    assert [x for x in range(width + 2) if all(x % p != r for p, r in labels)] == [0, width + 1]
    raw = (HERE / f"weights-{cutoff}.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest() == certificate["weight_sha256"]
    trees = json.loads(raw)
    stats = {"roots": 0, "internal": 0, "leaves": 0, "maxDepth": 0, "totalWeights": 0}
    margins = []

    def walk(node, sites, available, depth):
        if isinstance(node, dict):
            assert set(node) == {"p", "r", "on", "off"}
            p, r = node["p"], node["r"]
            assert r in available[p]
            stats["internal"] += 1
            walk(node["on"], [n for n in sites if n % p != r],
                 {q: choices for q, choices in available.items() if q != p}, depth + 1)
            other = dict(available)
            other[p] = available[p] - {r}
            walk(node["off"], sites, other, depth + 1)
            return
        assert len(node) == len(sites) and all(type(w) is int and w >= 0 for w in node)
        capacity = 0
        for p, choices in available.items():
            masses = [0] * p
            for n, weight in zip(sites, node):
                masses[n % p] += weight
            capacity += max((masses[r] for r in choices), default=0)
        margin = sum(node) - capacity
        assert margin > 0
        margins.append(margin)
        stats["leaves"] += 1
        stats["maxDepth"] = max(stats["maxDepth"], depth)
        stats["totalWeights"] += sum(w > 0 for w in node)

    triples = list(itertools.product(range(3), range(5), range(7)))
    assert set(trees) == {"".join(map(str, triple)) for triple in triples}
    half = (width + 1) // 2
    for triple in triples:
        key = "".join(map(str, triple))
        sites = [n for n in range(1, half + 1) if all(n % p != r for p, r in zip(odd_primes, triple))]
        walk(trees[key], sites, {p: set(range(p)) for p in odd_primes[3:]}, 0)
        stats["roots"] += 1
    stats.update(minMargin=min(margins), maxMargin=max(margins))
    assert all(certificate[key] == value for key, value in stats.items())
    return stats


if __name__ == "__main__":
    records = json.loads((HERE / "certificates.json").read_bytes())
    print(json.dumps({cutoff: verify(record) for cutoff, record in records.items()}, indent=2))
