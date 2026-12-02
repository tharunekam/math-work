#!/usr/bin/env python3
"""Private feasibility diagnostics for Sun's prime + Pell + twice Pell question.

This builds finite residue filters, not a proof of the conjecture or a public
claim. Every eventual counterexample must pass the separate exact verifier.
The --positive-indices mode searches the exact OEIS A154536 assertion;
the zero-index mode separately searches the weaker original assertion.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import time
from pathlib import Path


def pell_through(limit: int) -> tuple[list[int], int]:
    """All Pell values at most limit, followed by the first omitted value."""
    assert limit >= 0
    values = []
    a, b = 0, 1
    while a <= limit:
        values.append(a)
        a, b = b, 2 * b + a
    return values, a


def shifts_through(limit: int, n_parity: int, multiplier: int = 2,
                   positive_indices: bool = False) -> list[int]:
    values, omitted = pell_through(limit)
    assert omitted > limit
    if positive_indices:
        values = values[1:]
    return sorted({a + multiplier * b for a in values for b in values
                   if a + multiplier * b <= limit - 3
                   and (a + multiplier * b) % 2 != n_parity})


def crt(residues: list[int], moduli: list[int]) -> tuple[int, int]:
    value, modulus = 0, 1
    for residue, prime in zip(residues, moduli, strict=True):
        assert 0 <= residue < prime and math.gcd(modulus, prime) == 1
        step = ((residue - value) * pow(modulus, -1, prime)) % prime
        value += modulus * step
        modulus *= prime
    assert all(value % p == r for p, r in zip(moduli, residues, strict=True))
    return value, modulus


def residue_masks(shifts: list[int], moduli: list[int]) -> list[list[int]]:
    result = []
    for prime in moduli:
        rows = [0] * prime
        for index, shift in enumerate(shifts):
            rows[shift % prime] |= 1 << index
        result.append(rows)
    return result


def assess(limit: int, parity: int, moduli: list[int], restarts: int,
           seed: int, retain: int, positive_indices: bool = False) -> dict:
    start = time.monotonic()
    shifts = shifts_through(limit, parity, positive_indices=positive_indices)
    masks = residue_masks(shifts, moduli)
    full = (1 << len(shifts)) - 1
    rng = random.Random(seed)
    distinct: dict[tuple[int, ...], tuple[int, int]] = {}
    for iteration in range(restarts):
        choices = [rng.randrange(p) for p in moduli]
        # Coordinate descent is a heuristic for choosing filters only. It has
        # no role in deciding mathematical validity of a later certificate.
        for _ in range(40):
            changed = False
            order = list(range(len(moduli)))
            rng.shuffle(order)
            for j in order:
                others = 0
                for k, row in enumerate(masks):
                    if k != j:
                        others |= row[choices[k]]
                remaining = full ^ others
                scores = [(remaining & row).bit_count() for row in masks[j]]
                best = max(scores)
                if scores[choices[j]] != best:
                    choices[j] = rng.choice([r for r, score in enumerate(scores) if score == best])
                    changed = True
            if not changed:
                break
        covered = 0
        for row, choice in zip(masks, choices, strict=True):
            covered |= row[choice]
        key = tuple(choices)
        distinct[key] = (len(shifts) - covered.bit_count(), covered)
    ranked = sorted(distinct.items(), key=lambda item: (item[1][0], item[0]))[:retain]
    patterns = []
    for choices, (count, covered) in ranked:
        residues = [parity, *choices]
        all_moduli = [2, *moduli]
        value, modulus = crt(residues, all_moduli)
        # A covered shift is not automatically composite: n-shift might equal
        # its filtering prime. The scanner must explicitly handle that case.
        survivors = [shift for j, shift in enumerate(shifts) if not ((covered >> j) & 1)]
        patterns.append({
            "residues": residues, "moduli": all_moduli,
            "crt_value": value, "crt_modulus": modulus,
            "unfiltered_shift_count": count, "unfiltered_shifts": survivors,
        })
    return {
        "target": "sun-prime-plus-pell-plus-twice-pell",
        "status": "PRIVATE_FILTER_DIAGNOSTIC_NOT_A_PROOF",
        "scope": "Both indices are positive; multiplier is exactly two." if positive_indices else "Both indices are nonnegative; multiplier is exactly two.",
        "indices_lower_bound": 1 if positive_indices else 0,
        "upper_bound": limit, "n_parity": parity,
        "pell_count": len(pell_through(limit)[0]),
        "eligible_distinct_shift_count": len(shifts),
        "shift_sha256": hashlib.sha256(json.dumps(shifts, separators=(",", ":")).encode()).hexdigest(),
        "restarts": restarts, "seed": seed,
        "distinct_patterns": len(distinct), "patterns": patterns,
        "elapsed_seconds": time.monotonic() - start,
        "counterexample_found": False,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper", type=int, default=2**64 - 1)
    parser.add_argument("--parity", type=int, choices=(0, 1), required=True)
    parser.add_argument("--primes", type=int, nargs="+", default=[3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43])
    parser.add_argument("--restarts", type=int, default=500)
    parser.add_argument("--seed", type=int, default=6426501)
    parser.add_argument("--retain", type=int, default=64)
    parser.add_argument("--positive-indices", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    assert all(p > 2 and all(p % d for d in range(2, math.isqrt(p) + 1)) for p in args.primes)
    assert len(args.primes) == len(set(args.primes))
    result = assess(args.upper, args.parity, args.primes, args.restarts, args.seed, args.retain, args.positive_indices)
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "patterns"}))
    print(json.dumps({"best_survivor_count": result["patterns"][0]["unfiltered_shift_count"],
                      "modulus": result["patterns"][0]["crt_modulus"]}))


if __name__ == "__main__":
    main()
