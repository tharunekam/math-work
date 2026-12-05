"""Independently verify each integer inequality, each residue branch and the unit gap."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd, prod
from hashlib import sha256
from pathlib import Path
import json


def replay(certificate, upper, lower):
    content = certificate.read_bytes()
    data = json.loads(content)
    length = data["length"]
    cutoff = data["cutoff"]
    primes = [p for p in range(2, cutoff + 1) if all(p % d != 0 for d in range(2, p))]
    expected = set(product(range(2), range(3), range(5)))
    report = {"splits": 0, "leaves": 0, "arms": 0, "total_mass": 0, "least_margin": None,
              "max_weight": 0, "deepest_split": 0}

    def check(node, fixed):
        if "prime" in node:
            p = node["prime"]
            assert p in primes and p not in fixed and len(node["children"]) == p
            report["splits"] += 1
            report["arms"] += p
            for r, child in enumerate(node["children"]):
                check(child, fixed | {p: r})
            return
        assert node["type"] == "weights"
        samples = node["sites"]
        assert len({v for v, _ in samples}) == len(samples) > 0
        for n, w in samples:
            assert type(n) is int and 1 <= n <= length and type(w) is int and w > 0
            assert all(n % p != r for p, r in fixed.items())
        capacity = 0
        for p in primes:
            if p in fixed:
                continue
            assigned = Counter()
            for n, weight in samples:
                assigned[n % p] += weight
            capacity += max(assigned.values())
        total = sum(w for _, w in samples)
        margin = total - capacity
        assert margin > 0
        report["leaves"] += 1
        report["total_mass"] += total
        report["max_weight"] = max(report["max_weight"], max(w for _, w in samples))
        report["deepest_split"] = max(report["deepest_split"], len(fixed) - 3)
        report["least_margin"] = min(report["least_margin"] or margin, margin)

    assert length > 0 and length % 2 == 0 and primes[:3] == [2, 3, 5]
    profiles = [tuple(line["profile"]) for line in data["profiles"]]
    assert len(profiles) == len(set(profiles)) == 15
    assert set(profiles) == {r for r in expected if r[0] == 0}
    for row in data["profiles"]:
        check(row["tree"], dict(zip(primes, row["profile"])))
    for n in range(1, length + 1):
        reflected = length + 1 - n
        assert 1 <= reflected <= length and n % 2 != reflected % 2
        assert all(reflected % p == (length + 1 - n % p) % p for p in primes)
    upper_rows = [list(map(int, row.split())) for row in upper.read_text().splitlines()]
    assert len(upper_rows) == 30 and all(len(row) == 4 for row in upper_rows)
    assert {tuple(row[:3]) for row in upper_rows} == expected
    assert all(row[3] > 0 for row in upper_rows)
    lower_rows = [list(map(int, row.split())) for row in lower.read_text().splitlines()]
    solution = lower_rows[-1]
    assert len(solution) == 4 + len(primes) and solution[:3] == solution[4:7]
    residues = solution[4:]
    assert all(0 <= r < p for r, p in zip(residues, primes))
    assert all(any(n % p == r for p, r in zip(primes, residues)) for n in range(1, length))
    period = prod(primes)
    shift = sum((-r) * (period // p) * pow(period // p, -1, p)
                for p, r in zip(primes, residues)) % period
    assert all((shift + r) % p == 0 for p, r in zip(primes, residues))
    assert gcd(shift, period) == gcd(shift + length, period) == 1
    assert all(gcd(shift + n, period) > 1 for n in range(1, length))
    return {"cutoff": cutoff, "Y": length - 1, "uncoverable_length": length,
            "primes": primes, "residues": residues, "primorial": period,
            "consecutive_units": [shift, shift + length], "proof": report,
            "certificate_sha256": sha256(content).hexdigest(),
            "exact_bitmask_nodes": sum(row[3] for row in upper_rows)}


if __name__ == "__main__":
    parser = ArgumentParser()
    for arg in ("certificate", "upper", "lower"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(replay(args.certificate, args.upper, args.lower), indent=2))
