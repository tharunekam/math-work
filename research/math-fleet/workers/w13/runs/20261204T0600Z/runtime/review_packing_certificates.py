#!/usr/bin/env python3
"""Independent arithmetic review of saved research certificates.

This reads existing artifacts without rerunning their search or Lean checker.
Explicit residue packs are validated without factoring or primality tests.
The separate mass-table consistency check uses the recorded prime powers and
SymPy's primality routine; it is not a Lean proof of those numerical rows.
"""
from collections import Counter
from datetime import datetime, timezone
from hashlib import sha256
import gzip
import json
from math import prod
from pathlib import Path
import re

import sympy


BASE = Path(__file__).resolve().parent.parent
GLOBAL = BASE / "global"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_artifact(path):
    """Hashes and JSON always refer to the original, decompressed bytes."""
    if path.exists():
        return path.read_bytes()
    archived = path.with_name(path.name + ".gz")
    return gzip.decompress(archived.read_bytes())


def digest(path):
    return sha256(read_artifact(path)).hexdigest()


def main():
    inputs = [
        "DivisorPacking.lean", "DivisorPacking.receipt.json",
        "DivisorPacking.stdout.log", "mass_diagnostics.py",
        "mass_diagnostics.json", "divisor_packing_diagnostics.py",
        "divisor_packing_diagnostics.json",
        "baseline_packing_diagnostics.py", "baseline_packing_diagnostics.json",
        "smooth_mass_endpoint_rows.json",
    ]
    source = GLOBAL / "DivisorPacking.lean"
    receipt = json.loads((GLOBAL / "DivisorPacking.receipt.json").read_text())
    require(receipt["source_sha256"] == digest(source), "Lean source hash")
    require(receipt["exit_status"] == 0, "Lean receipt exit status")
    require(receipt["raw_stderr"] == "", "Lean receipt stderr")
    require(receipt["raw_stdout"] == (GLOBAL / "DivisorPacking.stdout.log").read_text(),
            "Lean receipt/raw log mismatch")
    expected = {
        "Erdos647DivisorPacking.twice_card_small_divisor_set_le",
        "Erdos647DivisorPacking.twice_card_residue_pack_le_mass",
        "Erdos647DivisorPacking.mass_excess_of_residue_pack",
        "Erdos647DivisorPacking.twice_card_residue_pack_add_baseline_le_mass",
        "Erdos647DivisorPacking.twice_card_residue_pack_add_small_divisors_le_mass",
        "Erdos647DivisorPacking.mass_excess_of_residue_pack_with_small_divisors",
    }
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", receipt["raw_stdout"])
    require(len(reports) == len(expected) and {name for name, _ in reports} == expected,
            "Lean axiom declaration set")
    for name, axioms in reports:
        require({a.strip() for a in axioms.split(",")} <=
                {"propext", "Classical.choice", "Quot.sound"}, name + " axioms")

    data = json.loads(read_artifact(GLOBAL / "mass_diagnostics.json"))
    packs = json.loads(read_artifact(GLOBAL / "divisor_packing_diagnostics.json"))
    require(data["script_sha256"] == digest(GLOBAL / "mass_diagnostics.py"),
            "mass script provenance")
    require(packs["script_sha256"] == digest(GLOBAL / "divisor_packing_diagnostics.py"),
            "pack script provenance")
    require(packs["input_sha256"] == digest(GLOBAL / "mass_diagnostics.json"),
            "pack input provenance")
    by_n = {entry["n"]: entry for entry in data["results"]}
    require(len(by_n) == len(data["results"]), "duplicate mass endpoints")
    require([entry["n"] for entry in packs["results"]] == list(by_n),
            "pack endpoint list")
    row_count = 0
    for n, entry in by_n.items():
        require(0 < entry["window"] < n < 2**64, "mass endpoint/window domain")
        require(len(entry["rows"]) == entry["window"], "mass row count")
        for d in entry["prime_cofactor_shifts"]:
            require(n % d == 0 and sympy.isprime(n // d - 1), "prime cofactor metadata")
        total = 0
        for k, row in enumerate(entry["rows"], 1):
            require(row["k"] == k and row["m"] == n-k, "mass shift indexing")
            factors = row["factorization"]
            require(all(isinstance(p, int) and isinstance(e, int) and p >= 2 and e > 0
                        for p, e in factors), "prime power domains")
            require(len({p for p, e in factors}) == len(factors), "repeated prime base")
            require(all(sympy.isprime(p) for p, e in factors), "prime power base")
            require(prod(p**e for p, e in factors) == n-k, "prime power reconstruction")
            tau = prod(e+1 for p, e in factors)
            total += tau
            require(row["tau"] == tau and row["mass"] == total, "mass accumulation")
            require(row["twice_mass_minus_budget"] == 2*total-k*(k+5), "mass margin")
            require(row["individual_excess"] == tau-k-2, "pointwise margin")
            row_count += 1
        first_pointwise = next((r["k"] for r in entry["rows"] if r["individual_excess"] > 0), None)
        first_mass = next((r["k"] for r in entry["rows"] if r["twice_mass_minus_budget"] > 0), None)
        peak = max(entry["rows"], key=lambda r: r["twice_mass_minus_budget"])
        require(first_pointwise == entry["first_pointwise_failure"], "first pointwise summary")
        require(first_mass == entry["first_mass_excess"], "first mass summary")
        require(entry["largest_mass_excess"] == {
            "k": peak["k"], "twice_mass_minus_budget": peak["twice_mass_minus_budget"]},
            "largest mass summary")

    certificates = []
    for endpoint in packs["results"]:
        n = endpoint["n"]
        for label in ("first_certificate", "strongest_certificate"):
            cert = endpoint[label]
            if cert is None:
                continue
            K, B, D = cert["K"], cert["B"], cert["D"]
            require(0 < K < n and 0 <= B, "pack endpoint domain")
            require(B*B < n-K, "strict pack square bound")
            require(len(D) == len(set(D)) == cert["D_count"], "pack distinctness/cardinality")
            require(all(isinstance(d, int) and K < d <= B and 0 < n % d <= K for d in D),
                    "pack residues/bounds")
            margin = 4*len(D)-K*(K+5)
            require(margin > 0 and margin == cert["four_D_count_minus_budget"], "strict pack margin")

            # Construct actual (shift, divisor) incidences and verify injective
            # pairing. This part needs no factorization or primality information.
            small, complementary = set(), set()
            counts = Counter()
            for d in D:
                k = n % d
                m = n-k
                require(m > 0 and m % d == 0, "pack predecessor divisibility")
                q = m // d
                require(q > B and m % q == 0, "pack complementary divisor")
                small.add((k, d))
                complementary.add((k, q))
                counts[k] += 2
            require(len(small) == len(complementary) == len(D), "incidence injection")
            require(small.isdisjoint(complementary), "small/complementary incidence overlap")
            require(sum(counts.values()) == 2*len(D), "incidence total")
            rows = by_n[n]["rows"][:K]
            require(all(counts[r["k"]] <= r["tau"] for r in rows), "pack/actual mass consistency")
            require(K*(K+5) < 2*sum(r["tau"] for r in rows), "certified actual mass excess")
            certificates.append({"n": n, "label": label, "K": K, "D_count": len(D),
                                 "margin": margin})

    baseline = json.loads(read_artifact(GLOBAL / "baseline_packing_diagnostics.json"))
    smooth = json.loads(read_artifact(GLOBAL / "smooth_mass_endpoint_rows.json"))
    require(baseline["script_sha256"] == digest(GLOBAL / "baseline_packing_diagnostics.py"),
            "baseline script provenance")
    for filename, recorded in baseline["input_sha256"].items():
        require(recorded == digest(GLOBAL / filename), "baseline input provenance: " + filename)
    all_endpoints = {**by_n, smooth["n"]: smooth}
    require([r["n"] for r in baseline["results"]] == list(all_endpoints),
            "baseline endpoint list")
    baseline_certificates = []
    for endpoint in baseline["results"]:
        n = endpoint["n"]
        for label in ("first_small_baseline_certificate", "first_universal_floor_certificate"):
            cert = endpoint[label]
            if cert is None:
                continue
            K, B, D = cert["K"], cert["B"], cert["D"]
            require(0 < K < n and K <= B and B*B < n-K, "baseline endpoint/square bounds")
            require(len(D) == len(set(D)) == cert["D_count"], "baseline D cardinality")
            require(all(K < d <= B and 0 < n % d <= K for d in D), "baseline residues")
            small_counts, all_pairs = [], set()
            for k in range(1, K+1):
                m = n-k
                small = {a for a in range(1, K+1) if m % a == 0}
                large = {d for d in D if n % d == k}
                require(small.isdisjoint(large), "baseline/fiber overlap")
                seed = small | large
                complement = {m//d for d in seed}
                require(all(0 < d <= B and m % d == 0 for d in seed), "baseline seed divisors")
                require(len(complement) == len(seed) and seed.isdisjoint(complement),
                        "baseline complement injection/separation")
                require(all(q > B and m % q == 0 for q in complement), "baseline complements")
                all_pairs.update((k, d) for d in seed | complement)
                small_counts.append(len(small))
            A = sum(small_counts)
            require(cert["small_divisor_count_by_shift"] == small_counts and
                    cert["small_divisor_count_total"] == A, "baseline small counts")
            require(A == sum((n-1)//d-(n-K-1)//d for d in range(1, K+1)),
                    "baseline floor interval count")
            U = sum(K//d for d in range(1, K+1))
            require(U <= A and U == cert["universal_floor_baseline"], "universal floor baseline")
            require(len(all_pairs) == 2*(len(D)+A), "baseline incidence total")
            margin = 4*(len(D)+A)-K*(K+5)
            require(margin > 0 and margin == cert["strengthened_margin"], "baseline margin")
            floor_margin = 4*(len(D)+U)-K*(K+5)
            require(floor_margin == cert["universal_floor_margin"], "universal floor margin")
            if label == "first_universal_floor_certificate":
                require(floor_margin > 0, "positive universal floor certificate")
            actual_mass = 0
            for k, row in enumerate(all_endpoints[n]["rows"][:K], 1):
                factors = row["factorization"]
                require(all(p >= 2 and e > 0 and sympy.isprime(p) for p, e in factors),
                        "baseline actual-mass prime powers")
                require(len({p for p, e in factors}) == len(factors), "baseline prime distinctness")
                require(prod(p**e for p, e in factors) == n-k, "baseline mass reconstruction")
                actual_mass += prod(e+1 for p, e in factors)
            require(cert["actual_mass"] == actual_mass and len(all_pairs) <= actual_mass,
                    "baseline actual-mass consistency")
            baseline_certificates.append({"n": n, "label": label, "K": K,
                                          "D_count": len(D), "small_count": A, "margin": margin})

    output = {
        "reviewed_at": datetime.now(timezone.utc).isoformat(),
        "status": "PASS",
        "reviewer": "/root/local_toolchain",
        "checker_sha256": digest(Path(__file__)),
        "source_hashes": {name: digest(GLOBAL/name) for name in inputs},
        "artifact_hash_basis": "Original decompressed bytes; .json.gz is accepted when the .json file is absent.",
        "lean_source_receipt_and_six_axiom_reports_match": True,
        "mass_endpoints_checked": len(by_n), "mass_rows_checked": row_count,
        "saved_certificate_records_checked": len(certificates),
        "certified_distinct_endpoints": len({c["n"] for c in certificates}),
        "saved_baseline_certificate_records_checked": len(baseline_certificates),
        "baseline_certified_distinct_endpoints": len({c["n"] for c in baseline_certificates}),
        "certificate_integer_checks_use_no_factorization_or_primality": True,
        "mass_table_check_uses_sympy_version": sympy.__version__,
        "certificates": certificates,
        "baseline_certificates": baseline_certificates,
        "scope": "Independent artifact and integer-certificate audit. No Lean recompile, no interval exclusion, and no full-root proof. Saved first/strongest positive certificates were validated; optimality or absence of other certificates is not certified by this audit.",
    }
    path = Path(__file__).with_name("DIVISOR_PACKING_DATA_REVIEW.json")
    path.write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({k: v for k, v in output.items()
                      if k not in ("source_hashes", "certificates", "baseline_certificates")}, indent=2))


if __name__ == "__main__":
    main()
