"""An independent arithmetic audit of the frozen Hou–Zeng wheel certificates.

Uses full integer Fibonacci values rather than the searcher's modular recurrence,
integer power inequalities rather than logarithms, and a recursive primality check.
This verifies finite certificates, not the unbounded Hou–Zeng conjecture.
"""
from pathlib import Path
from math import gcd, prod
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]
THEORY = ROOT / "theory"


def check_prime_tree(records, targets):
    done = {2}
    active = set()

    def visit(n):
        if n in done:
            return
        assert n > 2 and n not in active
        active.add(n)
        record = records[str(n)]
        factors = [(int(q), exponent) for q, exponent in record["factors"].items()]
        assert factors and all(1 < q < n and type(e) is int and e > 0 for q, e in factors)
        assert prod(q ** e for q, e in factors) == n - 1
        for q, _ in factors:
            visit(q)
        witness = record["witness"]
        assert type(witness) is int and 1 < witness < n
        assert pow(witness, n - 1, n) == 1
        for q, _ in factors:
            assert gcd(pow(witness, (n - 1) // q, n) - 1, n) == 1
        active.remove(n)
        done.add(n)

    for n in targets:
        visit(n)
    return len(done)


def check(name):
    assignment = json.loads((THEORY / (name + ".json")).read_text())
    receipt = json.loads((THEORY / (name + "-certificate.json")).read_text())
    primes = sorted(map(int, assignment))
    residues = {int(p): r for p, r in assignment.items()}
    prime_tree = json.loads((THEORY / "pratt-certificates.json").read_text())
    prime_count = check_prime_tree(prime_tree, primes)
    denominator = receipt["denominator"]
    weights = {int(p): k for p, k in receipt["lower_weight_numerator"].items()}
    assert set(weights) == set(primes)
    for p, k in weights.items():
        assert 0 <= residues[p] < p
        half = (p + 1) // 2
        assert p ** k * half ** denominator <= p ** denominator
        assert p ** denominator < p ** (k + 1) * half ** denominator
    fibs = [0, 1]
    for _ in range(10080):
        fibs.append(fibs[-1] + fibs[-2])
    for p in primes:
        assert fibs[10080] % p == 0 and fibs[10081] % p == 1
    masks = [[p for p in primes if fibs[s] % p == residues[p]] for s in range(10080)]
    scores = [sum(weights[p] for p in ps) for ps in masks]
    minimum = min(scores[::3])
    odd_missing = sum(not masks[s] for s in range(10080) if s % 3)
    assert minimum == receipt["even_min_lower_weight_numerator"]
    assert [s for s in range(0, 10080, 3) if scores[s] == minimum] == receipt["even_worst_indices_modulo_10080"]
    assert odd_missing == receipt["odd_Fibonacci_cells_without_a_witness"]
    assert 2 * minimum > denominator
    # Recover the actual odd CRT residue and verify every congruence.
    modulus, residue = 2, 1
    for p in primes:
        residue += modulus * ((residues[p] - residue) * pow(modulus, -1, p) % p)
        modulus *= p
    assert 0 <= residue < modulus and residue % 2 == 1
    assert all(residue % p == residues[p] for p in primes)
    return {
        "wheel": name, "wheel_primes": len(primes),
        "recursively_verified_primes": prime_count, "period_checked": 10080,
        "even_min_weight_lower_bound": [minimum, denominator],
        "odd_cells_without_witness": odd_missing,
        "largest_least_even_witness": max(min(masks[s]) for s in range(0, 10080, 3)),
        "crt_modulus": str(modulus), "crt_residue": str(residue),
        "modulus_bits": modulus.bit_length(), "residue_bits": residue.bit_length(),
        "input_sha256": hashlib.sha256((THEORY / (name + ".json")).read_bytes()).hexdigest(),
        "root_established": False,
    }


if __name__ == "__main__":
    report = {"status": "PASS", "wheels": [check("weighted-48-improved"), check("weighted-joint-55")]}
    output = Path(__file__).with_suffix(".json")
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))
