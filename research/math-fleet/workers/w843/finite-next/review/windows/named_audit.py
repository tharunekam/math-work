"""Validate the precise kernel declarations for the unreflected constituent certificates."""
from hashlib import sha256
import json
import re


def expected(cutoff):
    ns = "Fleet687.Exact" + str(cutoff) + "."
    return {
        "WeightedCover": {"Fleet687.Weighted." + s for s in (
            "leafOK_of_bucketOK", "blockedFromPrimes_of_leaf", "blockedFromPrimes_of_all_residues")},
        "Reflection" + str(cutoff): {ns + s for s in ("coversFromPrimes_flip", "no_cover_of_even_profile")},
        "Witness" + str(cutoff): {ns + s for s in (
            "integer_cover", "translated_residues", "period_eq_prime_product", "consecutive_units")},
        "Cases" + str(cutoff): {ns + "no_cover_from_primes"},
        "Exact" + str(cutoff): {ns + s for s in (
            "cover_lower", "not_cover_upper", "cover_iff", "exact_on_interval")},
    }


def verify(cutoff, modules, commands, success, source_bytes, original_log):
    wanted = expected(cutoff)
    if [row["module"] for row in commands] != modules or len(set(modules)) != len(modules):
        raise ValueError("kernel module order or uniqueness differs")
    reports = sum(len(names) for names in wanted.values())
    if not set(wanted) <= set(modules) or success != {"modules": len(modules), "exit": 0, "theorems": reports}:
        raise ValueError("kernel coverage or exact declaration set differs")
    for row in commands:
        module = row["module"]
        data = source_bytes(module)
        log = original_log(module)
        if row["exit"] != 0 or sha256(data).hexdigest() != row["source_sha256"]:
            raise ValueError("unsuccessful exit or source digest mismatch: " + module)
        if not re.fullmatch(r"[a-f0-9]{64}", row["olean_sha256"]):
            raise ValueError("no original compiled-object digest: " + module)
        if re.search(r"\b(?:sorryAx|sorry|admit|axiom|unsafe|native_decide|implemented_by)\b",data.decode()) or "sorryAx" in log or "warning:" in log or "error:" in log:
            raise ValueError("disallowed source or diagnostic: " + module)
        if set(row["axioms"]) != wanted.get(module, set()):
            raise ValueError("different named axiom inventory: " + module)
        for name, aa in row["axioms"].items():
            pattern = "'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])"
            hits = re.findall(pattern, log)
            if len(hits) != 1 or sorted(s.strip() for s in hits[0].split(",") if s.strip()) != aa:
                raise ValueError("missing or inconsistent original stdout: " + name)
            if not set(aa) <= {"propext", "Classical.choice", "Quot.sound"}:
                raise ValueError("nonstandard proof dependency: " + name)
    return {"modules": len(modules), "reports": reports, "exact": sorted(wanted["Exact" + str(cutoff)]), "exit": 0}
