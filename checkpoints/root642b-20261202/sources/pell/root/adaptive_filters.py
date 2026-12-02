#!/usr/bin/env python3
"""Finite candidate generation with jointly selected Pell-period prime filters.

This is a heuristic search distribution, not a periodic cover or a proof.
Any returned integer still needs independent exact and Lean verification.
"""
import argparse
import hashlib
import json
import math
import random
import time
from pathlib import Path

from pell_cover import crt, shifts_through, pell_through
from prepare_scan import prepare_records


def build(primes, parity, upper, budget, restarts, retain, seed):
    rng = random.Random(seed)
    shifts = shifts_through(upper, parity, positive_indices=True)
    full = (1 << len(shifts)) - 1
    buckets = {}
    for q in primes:
        groups = {}
        for i, x in enumerate(shifts):
            groups[x % q] = groups.get(x % q, 0) | (1 << i)
        buckets[q] = sorted(((m.bit_count(), r, m) for r, m in groups.items()), reverse=True)

    def best(q, uncovered):
        maximum, ties = -1, []
        for count, residue, mask in buckets[q]:
            if count < maximum:
                break
            gain = (mask & uncovered).bit_count()
            if gain > maximum:
                maximum, ties = gain, [(residue, mask)]
            elif gain == maximum:
                ties.append((residue, mask))
        r, m = rng.choice(ties)
        return maximum, r, m

    distinct = {}
    for iteration in range(restarts):
        chosen, covered, modulus = {}, 0, 2
        jitter = {q: math.exp(rng.uniform(-0.25, 0.25)) for q in primes}
        while True:
            options = []
            for q in primes:
                if q in chosen or modulus * q > budget:
                    continue
                gain, residue, mask = best(q, full ^ covered)
                options.append((gain / math.log(q) * jitter[q], q, residue, mask))
            if not options:
                break
            _, q, residue, mask = max(options)
            chosen[q] = (residue, mask)
            covered |= mask
            modulus *= q
        for _ in range(12):
            changed = False
            order = list(chosen)
            rng.shuffle(order)
            for q in order:
                others = 0
                for p, (_, mask) in chosen.items():
                    if p != q:
                        others |= mask
                old_gain = (chosen[q][1] & (full ^ others)).bit_count()
                gain, residue, mask = best(q, full ^ others)
                if gain > old_gain:
                    chosen[q] = (residue, mask)
                    changed = True
            if not changed:
                break
        moduli = [2, *sorted(chosen)]
        residues = [parity, *(chosen[q][0] for q in moduli[1:])]
        covered = 0
        for _, mask in chosen.values():
            covered |= mask
        survivors = [x for i, x in enumerate(shifts) if not ((covered >> i) & 1)]
        value, modulus = crt(residues, moduli)
        # Bound the actual number of progression values per retained pattern.
        if modulus < upper // 100_000:
            continue
        correction = math.prod(q / (q - 1) for q in moduli)
        key = tuple(zip(moduli, residues))
        distinct[key] = {
            "residues": residues, "moduli": moduli,
            "crt_value": value, "crt_modulus": modulus,
            "unfiltered_shift_count": len(survivors), "unfiltered_shifts": survivors,
            "heuristic_prime_exposure": len(survivors) * correction,
        }
        if iteration % 32 == 0:
            print(json.dumps({"parity": parity, "restart": iteration,
                              "retained_distinct": len(distinct),
                              "latest_survivors": len(survivors)}), flush=True)
    patterns = sorted(distinct.values(), key=lambda p: (p["heuristic_prime_exposure"], p["unfiltered_shift_count"]))[:retain]
    assert patterns
    return {
        "target": "oeis-a154536", "status": "PRIVATE_FILTER_DIAGNOSTIC_NOT_A_PROOF",
        "scope": "Both indices are positive; multiplier is exactly two.",
        "indices_lower_bound": 1, "upper_bound": upper, "n_parity": parity,
        "pell_count": len(pell_through(upper)[0]),
        "eligible_distinct_shift_count": len(shifts),
        "shift_sha256": hashlib.sha256(json.dumps(shifts, separators=(",", ":")).encode()).hexdigest(),
        "restarts": restarts, "seed": seed, "candidate_primes": primes,
        "distinct_patterns": len(distinct), "patterns": patterns,
        "counterexample_found": False,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--period-primes", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--restarts", type=int, default=256)
    args = parser.parse_args()
    assert __debug__
    supplied = json.loads(args.period_primes.read_text())
    primes = sorted({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53, *[r["p"] for r in supplied if r["period"] <= 80]})
    assert all(q > 2 and all(q % d for d in range(2, math.isqrt(q) + 1)) for q in primes)
    upper, lower = 2**64 - 1, 10**18 + 1
    started = time.monotonic()
    records = [build(primes, parity, upper, upper // 4000, args.restarts, 96,
                     64265341 + parity) for parity in (0,1)]
    args.output.with_suffix(".filters.json").write_text(json.dumps(records, separators=(",", ":")) + "\n")
    scan_input, _ = prepare_records(records, lower, upper)
    args.output.with_suffix(".txt").write_text(scan_input)
    summary = {"lower": str(lower), "upper": str(upper), "seconds": time.monotonic() - started,
               "patterns": sum(len(r["patterns"]) for r in records),
               "maximum_progression_visits": sum((upper-lower)//p["crt_modulus"]+1 for r in records for p in r["patterns"]),
               "best_survivors": [r["patterns"][0]["unfiltered_shift_count"] for r in records],
               "best_heuristic_exposure": [r["patterns"][0]["heuristic_prime_exposure"] for r in records],
               "input_sha256": hashlib.sha256(scan_input.encode()).hexdigest(),
               "period_prime_input_sha256": hashlib.sha256(args.period_primes.read_bytes()).hexdigest(),
               "scope": "Finite candidate generation only, no mathematical result."}
    args.output.with_suffix(".preparation.json").write_text(json.dumps(summary,indent=2)+"\n")
    print(json.dumps(summary), flush=True)


if __name__ == "__main__":
    main()
