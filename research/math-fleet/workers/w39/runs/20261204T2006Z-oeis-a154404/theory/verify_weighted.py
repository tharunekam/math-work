"""Verify wheel weights by integer powers and every prime by an independent recursive certificate."""

import argparse
import json
from collections import Counter
from math import isqrt, log
from pathlib import Path

from verify_prime_certificates import verify_primes


HERE = Path(__file__).resolve().parent


def lower_weight(prime, denominator):
    # This integer comparison certifies w >= k/denominator without float arithmetic.
    # A float provides only the first trial k; both bracketing inequalities are checked.
    half = (prime + 1) // 2
    k = int(denominator * log(prime / half) / log(prime))
    power = half ** denominator
    reference = prime ** denominator
    while prime ** k * power > reference:
        k -= 1
    while prime ** (k + 1) * power <= reference:
        k += 1
    assert prime ** k * power <= reference < prime ** (k + 1) * power
    return k


def verify(path, denominator):
    residues = {int(p): r for p, r in json.loads(path.read_text()).items()}
    canonical = json.loads((HERE / "gh0stblock-48-residues.json").read_text())
    core = {int(p) for p in canonical}
    extra = set(residues) - core
    assert core <= set(residues)
    verified_tree_size = verify_primes(residues)
    # In addition to the recursive proof for all factors, directly trial-divide
    # the seven new small primes to cross-check their membership and primality.
    assert all(3 <= p < 1000000 and all(p % d for d in range(2, isqrt(p) + 1)) for p in extra)
    weights = {p: lower_weight(p, denominator) for p in residues}
    witnesses = [[] for _ in range(10080)]
    for prime, desired in residues.items():
        assert 0 <= desired < prime
        a, b = 0, 1
        for cell in witnesses:
            if a == desired:
                cell.append(prime)
            a, b = b, (a + b) % prime
        assert (a, b) == (0, 1)
    totals = [sum(weights[p] for p in cell) for cell in witnesses]
    even_min = min(totals[::3])
    even_min_cells = [s for s in range(0, 10080, 3) if totals[s] == even_min]
    return {
        "source_residues": path.name,
        "recursive_primality_tree_size": verified_tree_size,
        "additional_primes_proven_by_trial_division": sorted(extra),
        "denominator": denominator,
        "lower_weight_numerator": {str(p): value for p, value in weights.items()},
        "even_min_lower_weight_numerator": even_min,
        "even_worst_indices_modulo_10080": even_min_cells,
        "even_first_worst_witnesses": witnesses[even_min_cells[0]],
        "even_witness_multiplicity": dict(sorted(Counter(len(row) for row in witnesses[::3]).items())),
        "even_cells_without_weight_greater_than_half": sum(2 * v <= denominator for v in totals[::3]),
        "odd_Fibonacci_cells_without_a_witness": sum(not witnesses[s] for s in range(10080) if s % 3),
        "largest_least_witness_on_even_Fibonacci_cells": max(min(cell) for cell in witnesses[::3]),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("residues", type=Path)
    parser.add_argument("--denominator", type=int, default=1000)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = verify(args.residues, args.denominator)
    report = json.dumps(result, indent=2) + "\n"
    if args.output:
        args.output.write_text(report)
    print(report)
