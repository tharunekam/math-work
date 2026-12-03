#!/usr/bin/env python3
"""Transform an existing exact table; do not rerun a partition or cyclotomic scan."""
from fractions import Fraction as Q
import hashlib
import json
from math import prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIMES_THROUGH_32 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def number(value):
    assert set(value) == {"numerator", "denominator"}
    assert type(value["numerator"]) is int and type(value["denominator"]) is int
    assert value["denominator"] > 0
    return Q(value["numerator"], value["denominator"])


def rational(value):
    return {"numerator": value.numerator, "denominator": value.denominator}


def main():
    data = (HERE / "inputs/GROUPED_PROBE.json").read_bytes()
    source = (HERE / "inputs/grouped_probe.py").read_bytes()
    assert identity(data)["git_blob"] == "902e07a5c8ca1f81997cced3289a0046ec477df9"
    assert identity(source)["git_blob"] == "05703c97dcb31aae187528c38d95e9ab7f70714d"
    table = json.loads(data)
    assert table["script_sha256"] == identity(source)["sha256"]
    assert table["range_inclusive"] == [2, 32]
    assert [row["n"] for row in table["records"]] == list(range(2, 33))
    f, a = {1: Q(0)}, {1: Q(0)}
    normalized = []
    for row in table["records"]:
        n = row["n"]
        total = number(row["total"])
        assert sum((Q(g["numerator"], g["denominator"]) for g in row["groups"]), Q(0)) == total
        # The source's contribution is n*product(local)/z. Dividing by this
        # positive scale gives the normalized full moment sum F_n(1).
        scale = n * prod(p + 1 for p in PRIMES_THROUGH_32 if p <= n)
        f[n] = total / scale
        a[n] = 3 * f[n] if n % 2 else f[n] - f[n // 2] / 2 + a[n // 2] / 3
        normalized.append({"n": n, "stored_total": rational(total), "positive_scale": scale,
                           "F": rational(f[n]), "A": rational(a[n])})
    rows = []
    for m in range(1, 17):
        defect = a[2 * m] - a[m] / 4
        rows.append({"m": m, "A_m": rational(a[m]), "A_2m": rational(a[2 * m]),
                     "quarter_defect": rational(defect), "holds": defect >= 0,
                     "ratio": rational(a[2 * m] / a[m]) if a[m] > 0 else None})
    failures = [row for row in rows if not row["holds"]]
    smallest_defect = min(rows, key=lambda row: number(row["quarter_defect"]))
    smallest_ratio = min((row for row in rows if row["ratio"] is not None),
                         key=lambda row: number(row["ratio"]))
    assert not failures
    assert smallest_defect["m"] == 8 and number(smallest_defect["quarter_defect"]) == Q(215, 4032)
    assert smallest_ratio["m"] == 2 and number(smallest_ratio["ratio"]) == Q(1, 2)
    assert a[7] == Q(1, 6) and a[14] == Q(23, 96)
    result = {
        "repository": "tharunekam/open-math-agents",
        "source_commit": "9ce33c73cbe0b4175331ca7e02b642dc1fcd199f",
        "source_directory": "research/math-fleet/workers/w10/runs/20261130T040152Z/sign-route-audit",
        "status": "no_quarter_dilation_failure_in_existing_table",
        "input_identities": {"GROUPED_PROBE.json": identity(data), "grouped_probe.py": identity(source)},
        "script_sha256": identity(Path(__file__).read_bytes())["sha256"],
        "existing_degree_range": [2, 32], "comparison_m_range": [1, 16],
        "boundary_at_one": {"F": rational(Q(0)), "A": rational(Q(0)), "source": "proved transfer boundary"},
        "normalization": "F_n=b_n/(n*product_(prime p<=n)(p+1))",
        "reconstruction": "A_odd=3F_odd; A_(2m)=F_(2m)-F_m/2+A_m/3",
        "normalized_existing_records": normalized, "comparisons": rows, "failures": failures,
        "minimum_observed_defect": smallest_defect,
        "minimum_observed_ratio_with_positive_denominator": smallest_ratio,
        "new_partition_enumeration": False, "new_cyclotomic_calculation": False,
        "source_probe_rerun": False, "range_extended": False, "universal_inequality_proved": False,
        "lean_checked": False, "remote_mutations": False,
    }
    (HERE / "EXISTING_RANGE_RESULT.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"comparisons": len(rows), "failures": failures,
                      "minimum_defect": "215/4032 at m=8", "minimum_ratio": "1/2 at m=2",
                      "range_extended": False}, indent=2))


if __name__ == "__main__":
    main()
