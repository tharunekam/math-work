"""Validate the embedded Lucas certificates, both successor paths and the exact H1 table."""
import argparse
import ast
from functools import cache
import hashlib
import json
import math
from pathlib import Path
import re

parser = argparse.ArgumentParser()
parser.add_argument("reduction", type=Path)
parser.add_argument("proof", type=Path)
args = parser.parse_args()
reduction = args.reduction.read_text()
proof = args.proof.read_text()
table = dict((int(level), ast.literal_eval(values)) for level, values in
             re.findall(r"\((\d+), (\[[\d, ]+\])\)", reduction.split("def H2 : Prop")[0]))
certs = {}
for p, g, fuel, fs in re.findall(r"prime_of_lucas (\d+) (\d+) (\d+) (\[[\d, ()]+\])", proof):
    row = int(g), int(fuel), ast.literal_eval(fs)
    if int(p) in certs:
        assert certs[int(p)] == row
    certs[int(p)] = row

@cache
def verify_prime(p):
    assert p >= 2
    if p in certs:
        g, fuel, factors = certs[p]
        assert 2 <= g < p < 16 ** fuel
        assert len({q for q, _ in factors}) == len(factors)
        assert math.prod(q ** e for q, e in factors) == p - 1
        assert pow(g, p - 1, p) == 1
        for q, e in factors:
            assert 1 < q < p and e >= 1
            verify_prime(q)
            assert pow(g, (p - 1) // q, p) != 1
    else:
        assert all(p % i for i in range(2, math.isqrt(p) + 1))

for prime in certs:
    verify_prime(prime)
blocks = re.findall(r"namespace Unitary53OddLevel(\d+)\n(.*?)\nend Unitary53OddLevel\1\b", proof, re.S)
assert len(blocks) == len(table) == 6
report = {}
for level, block in blocks:
    level = int(level)
    ordinary = set(ast.literal_eval(re.search(r"private def ordinaryPrimes : List ℕ :=\s*(\[[\d, ]+\])", block)[1]))
    for prime in ordinary:
        assert prime not in (2, 53)
        verify_prime(prime)
    exclusions = block.split("theorem exclusions ", 1)[1]
    seen = []
    counts = {"square_path": 0, "meeting_paths": 0, "successor_edges": 0}
    for section in exclusions.split("· apply ")[1:]:
        route = section.split(" h unique ordinary")[0]
        counts[route] += 1
        q, p = (int(re.search(r"\("+x+r" := (\d+)\)", section)[1]) for x in ("q", "p"))
        r = int(re.search(r"\(r := (\d+)\)", section)[1])
        modulus, cofactor, witness, fuel = map(int, re.search(r"dvd_pow_add_one_of_powMod 53 \((\d+)\s*\*\s*(\d+)\) (\d+) (\d+)", section).groups())
        assert modulus == 2 ** level and witness == q
        assert modulus * cofactor < 16 ** fuel
        assert pow(53, modulus * cofactor, q) == q - 1
        assert {q, p, r} <= ordinary
        paths = [ast.literal_eval(v) for v in re.findall(r"\[[\d, ]*\]", section)]
        if route == "square_path":
            assert (p + 1) % (r*r) == 0
            ends = [p]
        else:
            assert route == "meeting_paths"
            s = int(re.search(r"\(s := (\d+)\)", section)[1])
            assert s in ordinary and s != p and (p+1)%r == (s+1)%r == 0
            ends = [p, s]
        assert len(paths) == len(ends)
        for path, end in zip(paths, ends):
            previous = q
            for tip in path:
                assert tip in ordinary and (previous + 1) % tip == 0
                previous = tip
                counts["successor_edges"] += 1
            assert previous == end
        seen.append(cofactor)
    assert seen == table[level] and len(seen) == len(set(seen))
    report[level] = dict(cofactors=seen, **counts)
assert set(report) == set(table)
print(json.dumps(dict(
    scope="Independent integer checks of the exact seed, path, collision and Lucas certificates in the Lean child.",
    reduction_sha256=hashlib.sha256(args.reduction.read_bytes()).hexdigest(),
    proof_sha256=hashlib.sha256(args.proof.read_bytes()).hexdigest(),
    candidate_rows=sum(map(len, table.values())), distinct_lucas_certificates=len(certs),
    distinct_primes_checked=verify_prime.cache_info().currsize, levels=report), indent=2))
