#!/usr/bin/env python3
"""Independent integer-only verification of a proposed Pell counterexample.

No residue filters or probable-prime assertions are trusted here. Each possible
odd prime is excluded by a proper divisor or a coprime Fermat witness. Failure
to construct such a certificate is reported as uncertified, never as success.
"""
import argparse
import hashlib
import json
import math
from pathlib import Path


def check_candidate(n: int, multiplier: int = 2, positive_indices: bool = False) -> dict:
    assert isinstance(n, int) and n > 5
    assert isinstance(multiplier, int) and multiplier >= 1
    # Intentionally independent of pell_cover.py and every filter artifact.
    sequence = [0, 1]
    while sequence[-1] <= n:
        sequence.append(2 * sequence[-1] + sequence[-2])
    assert all(a < b for a, b in zip(sequence, sequence[1:]))
    assert sequence[-1] > n
    values = sequence[1:-1] if positive_indices else sequence[:-1]
    shifts = sorted({a + multiplier * b for a in values for b in values
                     if a + multiplier * b <= n - 3
                     and (n - a - multiplier * b) % 2 == 1})
    certificates = []
    unresolved = []
    for shift in shifts:
        q = n - shift
        assert q >= 3 and q % 2 == 1
        certificate = None
        for d in range(3, min(2000, math.isqrt(q)) + 1, 2):
            if q % d == 0:
                assert 1 < d < q
                certificate = {"shift": str(shift), "kind": "proper_divisor", "divisor": d}
                break
        if certificate is None:
            for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
                g = math.gcd(a, q)
                if 1 < g < q:
                    certificate = {"shift": str(shift), "kind": "proper_divisor", "divisor": g}
                    break
                if g == 1:
                    residue = pow(a, q - 1, q)
                    if residue != 1:
                        assert 1 <= a and a % q != 0
                        certificate = {"shift": str(shift), "kind": "fermat_witness",
                                       "base": a, "residue": str(residue)}
                        break
        if certificate is None:
            unresolved.append({"shift": str(shift), "prime_or_uncertified_integer": str(q)})
        else:
            certificates.append(certificate)
    return {
        "target": "sun-prime-plus-pell-plus-twice-pell" if multiplier == 2 else "NON_TARGET_SOFTWARE_CONTROL",
        "n": str(n), "multiplier": multiplier,
        "indices": "both positive" if positive_indices else "both nonnegative, including zero",
        "pell_values": list(map(str, values)), "first_omitted_pell": str(sequence[-1]),
        "eligible_distinct_shifts": len(shifts), "compositeness_certificates": certificates,
        "unresolved": unresolved,
        "status": "EXACT_COUNTEREXAMPLE_CERTIFICATE" if not unresolved else "UNCERTIFIED_NOT_A_COUNTEREXAMPLE_CLAIM",
        "lean_verified": False, "canonical_accepted": False, "prize_awarded": False,
    }


def replay(record: dict) -> None:
    # Reconstruct all finite bounds and coverage, then recheck every integer.
    expected = check_candidate(int(record["n"]), record["multiplier"], record["indices"] == "both positive")
    assert record == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int)
    parser.add_argument("--multiplier", type=int, default=2)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--replay", type=Path)
    parser.add_argument("--positive-indices", action="store_true")
    args = parser.parse_args()
    assert __debug__
    if args.replay:
        result = json.loads(args.replay.read_text())
        replay(result)
    else:
        result = check_candidate(args.n, args.multiplier, args.positive_indices)
        if args.output:
            args.output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ["target", "n", "multiplier", "status", "eligible_distinct_shifts"]}
                     | {"unresolved_count": len(result["unresolved"]),
                        "certificate_sha256": hashlib.sha256(json.dumps(result, sort_keys=True).encode()).hexdigest()}))


if __name__ == "__main__":
    main()
