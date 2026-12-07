"""Independently replay candidate coverage and all committed mathematical certificates."""
from argparse import ArgumentParser
from hashlib import sha256
from math import isqrt
from pathlib import Path
import csv
import json
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def prime(n):
    if n < 2:
        return False
    return all(n % d for d in range(2, isqrt(n) + 1))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    directory = args.directory
    data = json.loads((directory / "progression-window-20001-100000.json").read_text())
    with (directory / "all-families-100m.csv").open() as stream:
        families = list(csv.DictReader(stream))
    covered = {
        json.loads(line)[0]
        for line in (directory / "covered-families.jsonl").read_text().splitlines()
    }
    assert len(families) == 937 and len(covered) == 461
    expected = {}
    for family in families:
        f, c, start, period = map(int, (family["F"], family["C"], family["first_length"], family["period"]))
        if f in covered:
            continue
        first = max(0, (20001 - start + period - 1) // period)
        last = (100000 - start) // period
        for t in range(first, last + 1):
            expected[f, t] = (c, start + period * t, period)
    actual = {(r["F"], r["t"]): (r["C"], r["length"], r["period"]) for r in data["rows"]}
    assert len(actual) == len(data["rows"]) == len(expected) == 506
    assert actual == expected

    factors = 0
    unresolved = set()
    for row in data["rows"]:
        f, c, t, length = row["F"], row["C"], row["t"], row["length"]
        d = f - 10
        assert (10 * c * pow(10, length, d) + 1) % d == 0
        s = row["factor"]
        if s is None:
            unresolved.add((f, t))
            continue
        assert prime(s) and s <= 30000000 and s < 10 ** (length - 1)
        assert (10 * c * pow(10, length, d * s) + 1) % (d * s) == 0
        factors += 1
    assert factors == 440

    fermat = []
    for path in sorted(directory.glob("quotient-*-fermat.json")):
        certificate = json.loads(path.read_text())
        if not certificate["complete"]:
            continue
        row = certificate["input"]
        f, t, c, length = row["F"], row["t"], row["C"], row["length"]
        assert (f, t) in unresolved and actual[f, t] == (c, length, row["period"])
        power = 10 ** length
        q, remainder = divmod(10 * c * power + 1, f - 10)
        assert remainder == 0 and power // 10 <= q < power
        assert certificate["fermat_base"] == 2
        assert certificate["total_bits"] == certificate["bits_completed"] == (q - 1).bit_length()
        residue = pow(2, q - 1, q)
        assert residue == int(certificate["residue"]) and residue != 1
        assert certificate["fermat_pass"] is False
        unresolved.remove((f, t))
        fermat.append({"F": f, "t": t, "length": length,
                       "certificate_sha256": sha256(path.read_bytes()).hexdigest(),
                       "remainder_mod_1000000007": residue % 1000000007})
    receipt = {"candidate_count": len(actual), "proper_prime_factors_verified": factors,
               "fermat_witnesses_verified": len(fermat), "remaining": len(unresolved),
               "fermat": fermat}
    result = json.dumps(receipt, indent=2) + "\n"
    if args.output:
        args.output.write_text(result)
    print(result, end="")


if __name__ == "__main__":
    main()
