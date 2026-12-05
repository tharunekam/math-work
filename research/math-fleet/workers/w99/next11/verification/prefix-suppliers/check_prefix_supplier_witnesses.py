"""Independently verify the finite ranges and every explicit Lean multiplier witness."""
import argparse
import hashlib
import json
import math
from pathlib import Path
import re


def audit(source):
    text = source.decode()
    entries = []
    for branch, floor, forbidden in (
        ("After37", 38, (5, 17)),
        ("After43", 44, (5, 7, 11, 23, 19**2)),
    ):
        section = text.split("namespace " + branch + "\n", 1)[1].split("end " + branch + "\n", 1)[0]
        pattern = (r"theorem (min_[\d_]+) \{r.*?\(supply : (\d+) ∣ r \+ 1\) : "
                   r"(\d+) ≤ r :=\s*from_witnesses \(K := (\d+)\).*?\n    \[([0-9, ]+)\]")
        matches = re.findall(pattern, section, re.S)
        assert len(matches) == 15
        for name, divisor, minimum, limit, listed in matches:
            divisor, minimum, limit = map(int, (divisor, minimum, limit))
            witnesses = list(map(int, listed.split(",")))
            primes = list(map(int, name[4:].split("_")))
            assert len(witnesses) == limit and math.prod(primes) == divisor
            assert divisor * limit - 1 == minimum
            counts = dict(below_floor=0, factorization=0, forbidden_successor=0)
            for multiplier, witness in enumerate(witnesses):
                n = max(0, divisor * multiplier - 1)
                if n < floor:
                    counts["below_floor"] += 1
                elif witness >= 2 and n % witness == 0 and n // witness >= 2:
                    counts["factorization"] += 1
                elif witness in forbidden and (n + 1) % witness == 0:
                    counts["forbidden_successor"] += 1
                else:
                    raise ValueError((branch, name, multiplier, witness, n))
            assert minimum >= floor and all((minimum + 1) % x for x in forbidden)
            assert all(minimum % x for x in range(2, math.isqrt(minimum) + 1))
            entries.append(dict(branch=branch, theorem=name, required_primes=primes,
                                minimum=minimum, multiplier=limit, checked=counts))
    counts = {key: sum(e["checked"][key] for e in entries) for key in entries[0]["checked"]}
    return dict(source_sha256=hashlib.sha256(source).hexdigest(),
                arithmetic_source_commit="2c16b9386992d4fa7fc2cd41bfc796c8b27fb282",
                relation="Each smaller nonnegative multiplier is excluded by a displayed floor, a proper factorization, or a forbidden divisor of the successor. Each endpoint is prime and meets those necessary tests.",
                total_multipliers=sum(counts.values()), reasons=counts, bounds=entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean_file", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit(args.lean_file.read_bytes()), indent=2))
