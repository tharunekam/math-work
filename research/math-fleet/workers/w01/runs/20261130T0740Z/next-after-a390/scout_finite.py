#!/usr/bin/env python3
"""Bounded native witness intake for three existing leaves; never generates Lean."""
import hashlib
import json
from math import isqrt
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def fingerprint(path):
    raw = path.read_bytes()
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }


def main():
    root = Path(__file__).resolve().parent
    rows = {}
    divisor_cases = []
    for n in range(1, 61):
        sigma = sum(d for d in range(1, n + 1) if n % d == 0)
        k = next(k for k in range(1, n + 1) if prime(k * sigma + 1))
        assert 0 < k <= n and prime(k * sigma + 1)
        divisor_cases.append({"n": n, "k": k, "sigma": sigma, "prime": k * sigma + 1})
    rows["oeis-a072341.R1.H1"] = {
        "range": [1, 60], "case_count": 60,
        "largest_witness_k": max(r["k"] for r in divisor_cases),
        "largest_prime": max(r["prime"] for r in divisor_cases),
        "cases": divisor_cases,
    }

    quadratic_cases = []
    for n in range(3, 201):
        x, y, z = next(
            (x, y, z)
            for x in range(isqrt(n) + 1)
            for y in range(1, isqrt(n // 2) + 1)
            for z in range(1, isqrt(2 * n) + 1)
            if x*x + 2*y*y + z*(z+1)//2 == n
        )
        assert y > 0 and z > 0 and x*x + 2*y*y + z*(z+1)//2 == n
        assert z*(z+1) % 2 == 0
        quadratic_cases.append({"n": n, "x": x, "y": y, "z": z})
    rows["oeis-a290342.R1.H1"] = {
        "range": [3, 200], "case_count": 198,
        "largest_witness_coordinate": max(max(r[k] for k in ["x", "y", "z"]) for r in quadratic_cases),
        "cases": quadratic_cases,
    }

    representations = {}
    for x in range(6):
        for y in range(5):
            for z in range(5):
                for w in range(10):
                    n = x**3 + 2*y**3 + 3*z**3 + w*(w+1)*(w+2)//6
                    if n <= 200:
                        representations.setdefault(n, (x, y, z, w))
    assert set(representations) == set(range(201))
    cubic_cases = []
    for n in range(201):
        x, y, z, w = representations[n]
        assert x**3 + 2*y**3 + 3*z**3 + w*(w+1)*(w+2)//6 == n
        assert w*(w+1)*(w+2) % 6 == 0
        cubic_cases.append({"n": n, "x": x, "y": y, "z": z, "w": w})
    rows["oeis-a307981.R1.H1"] = {
        "range": [0, 200], "case_count": 201,
        "enumeration_limits_inclusive": {"x": 5, "y": 4, "z": 4, "w": 9},
        "cases": cubic_cases,
    }

    result = {
        "schema": "bounded-native-next-leaf-witness-intake-v1",
        "source_scope": "Existing registered H1 domains only; no new reductions or range extension.",
        "proof_or_lean_source_generated": False,
        "lean_executed": False,
        "kernel_acceptance": False,
        "target_claimed": False,
        "remote_mutation_performed": False,
        "targets": rows,
        "sources": {
            target.split(".")[0]: {
                name: fingerprint(root / target.split(".")[0] / (name + ".lean"))
                for name in ["statement", "reduction"]
            }
            for target in rows
        },
    }
    output = root / "BOUNDED_WITNESSES.json"
    output.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({
        "output": str(output), "sha256": fingerprint(output)["sha256"],
        "targets": {target: {k: v for k, v in row.items() if k != "cases"} for target, row in rows.items()},
    }))


if __name__ == "__main__":
    main()
