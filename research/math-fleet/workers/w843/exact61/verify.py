"""Verify every branch and leaf using integers, independently of LP and bitmask search."""
from itertools import product
from pathlib import Path
from collections import Counter
import hashlib
import json

ROOT = Path(__file__).resolve().parent
PRIMES = tuple(p for p in range(2, 62) if all(p % q for q in range(2, p)))
LENGTH = 132


def verify_tree(node, fixed, counts):
    if "prime" in node:
        prime = node["prime"]
        children = node["children"]
        assert prime in PRIMES and prime not in fixed and len(children) == prime
        counts["splits"] += 1
        counts["split_arms"] += prime
        for residue, child in enumerate(children):
            verify_tree(child, {**fixed, prime: residue}, counts)
        return
    assert node["type"] == "weights"
    samples = node["sites"]
    assert samples and len({n for n, _ in samples}) == len(samples)
    assert all(type(n) is int and 1 <= n <= LENGTH and type(w) is int and w > 0
               for n, w in samples)
    assert all(n % p != r for n, _ in samples for p, r in fixed.items())
    bound = 0
    for prime in PRIMES:
        if prime in fixed:
            continue
        masses = Counter()
        for n, weight in samples:
            masses[n % prime] += weight
        bound += max(masses.values())
    mass = sum(w for _, w in samples)
    assert mass > bound
    counts["leaves"] += 1
    counts["total_weight"] += mass
    counts["minimum_margin"] = min(counts["minimum_margin"], mass - bound)
    counts["maximum_weight"] = max(counts["maximum_weight"], max(w for _, w in samples))
    counts["maximum_split_depth"] = max(counts["maximum_split_depth"], len(fixed) - 3)


def main():
    raw = (ROOT / "certificate.json").read_bytes()
    data = json.loads(raw)
    result = json.loads((ROOT / "search-result.json").read_bytes())
    assert tuple(result["primes"]) == PRIMES
    rows = result["upper"]
    assert len(rows) == 30 and {tuple(r["fixed"]) for r in rows} == set(product(range(2),range(3),range(5)))
    assert all(r["length"] == 132 and r["residues"] is None for r in rows)
    witness = result["lower"]["residues"]
    assert len(witness) == len(PRIMES) and all(0 <= r < p for r,p in zip(witness,PRIMES))
    covered = [any(n % p == r for p,r in zip(PRIMES,witness)) for n in range(1,132)]
    assert all(covered)
    assert data["length"] == LENGTH and len(data["profiles"]) == 15
    assert {tuple(p["profile"]) for p in data["profiles"]} == set(product([0],range(3),range(5)))
    counts = dict(leaves=0,splits=0,split_arms=0,total_weight=0,minimum_margin=10**18,
                  maximum_weight=0, maximum_split_depth=0)
    for row in data["profiles"]:
        verify_tree(row["tree"],dict(zip(PRIMES[:3],row["profile"])),counts)
    # Reflection m -> 133-m interchanges the parity classes and permutes residues for every prime.
    for prime in PRIMES:
        for n in range(1,133):
            assert (133-n)%prime == (133 - n%prime)%prime
    print(json.dumps({"primes":PRIMES,"covered_positions":sum(covered),"lower_witness":witness,
                      "upper_length":LENGTH,"upper_weighted_certificate":counts,
                      "independent_decision_nodes":sum(r["nodes"] for r in rows),
                      "certificate_sha256":hashlib.sha256(raw).hexdigest()},indent=2))


if __name__ == "__main__":
    main()
