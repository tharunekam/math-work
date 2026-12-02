#!/usr/bin/env python3
"""Validate residue-filter data and create a search input, without a proof claim."""
import argparse
import hashlib
import json
import math
from pathlib import Path
from pell_cover import crt, shifts_through


def prepare_records(records, lower, upper):
    """Validate every bound/scope/filter before emitting uint64 scan input."""
    assert __debug__
    assert records
    assert 50_000_000_000_000 < lower <= upper < 2**64
    assert all(r["upper_bound"] == upper for r in records)
    lines = [f"{lower} {upper} {sum(len(r['patterns']) for r in records)}"]
    summaries = []
    for record in records:
        assert record["n_parity"] in (0, 1)
        assert record.get("indices_lower_bound", 0) in (0, 1)
        shifts = shifts_through(upper, record["n_parity"], positive_indices=record.get("indices_lower_bound", 0) == 1)
        assert hashlib.sha256(json.dumps(shifts, separators=(",", ":")).encode()).hexdigest() == record["shift_sha256"]
        for pattern in record["patterns"]:
            moduli, residues = pattern["moduli"], pattern["residues"]
            assert len(moduli) == len(residues) and moduli
            assert all(isinstance(q, int) and 2 <= q < 2**64 and
                       all(q % d for d in range(2, math.isqrt(q) + 1))
                       for q in moduli)
            assert all(math.gcd(q, r) == 1 for i, q in enumerate(moduli)
                       for r in moduli[i + 1:])
            assert all(isinstance(a, int) and 0 <= a < q
                       for q, a in zip(moduli, residues, strict=True))
            assert 2 in moduli and residues[moduli.index(2)] == record["n_parity"]
            value, modulus = crt(residues, moduli)
            assert 0 <= value < modulus < 2**64
            assert (value, modulus) == (pattern["crt_value"], pattern["crt_modulus"])
            survivors = [s for s in shifts if all(s % q != a for q, a in zip(moduli, residues, strict=True))]
            assert survivors == pattern["unfiltered_shifts"]
            assert len(survivors) == pattern["unfiltered_shift_count"]
            exceptions = sorted({s + q for s in shifts for q in moduli if q > 2
                                 and lower <= s + q <= upper and (s + q) % modulus == value})
            lines.append(f"{value} {modulus} {len(survivors)} {len(exceptions)}")
            lines.append(" ".join(map(str, survivors)))
            lines.append(" ".join(map(str, exceptions)))
            summaries.append({"value": str(value), "modulus": str(modulus),
                              "unfiltered_shifts": len(survivors), "small_prime_exceptions": len(exceptions)})
    return "\n".join(lines) + "\n", summaries


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("filters", type=Path, nargs="+")
    p.add_argument("--lower", type=int, default=50_000_000_000_001)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    records = [json.loads(x.read_text()) for x in args.filters]
    upper = records[0]["upper_bound"]
    scan_input, summaries = prepare_records(records, args.lower, upper)
    args.output.write_text(scan_input)
    args.output.with_suffix(".manifest.json").write_text(json.dumps({
        "lower": str(args.lower), "upper": str(upper), "patterns": summaries,
        "inputs_sha256": {str(x): hashlib.sha256(x.read_bytes()).hexdigest() for x in args.filters},
        "scan_input_sha256": hashlib.sha256(args.output.read_bytes()).hexdigest(),
        "status": "private search preparation; not a proof or public claim",
    }, indent=2) + "\n")
    print(json.dumps({"validated_patterns": len(summaries), "lower": str(args.lower), "upper": str(upper)}))


if __name__ == "__main__":
    main()
