#!/usr/bin/env python3
"""Reproducible sampled search with exact arithmetic rejection certificates.

This examines exactly 2**24 consecutive multipliers of 360360 above 10**24.
It never treats a probable-prime result as a proved prime, and rejects a
post-sieve candidate only after producing an explicit divisor list larger
than the corresponding Erdős 647 budget.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import gzip
import hashlib
import json
import math
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

import numpy as np
import sympy


W = 360360
T_START = 2775002775002775003
COUNT = 1 << 24
PRIME_BOUND = 65536
SHIFTS = (1, 2, 3, 4, 6, 12, 8, 24)
FORM_TEST_ORDER = (24, 12, 8, 6, 4, 3, 2, 1)
FACTOR_TIMEOUT_SECONDS = 4.0
FACTOR_WORKERS = 4


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, data: object) -> None:
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def primes_through(limit: int) -> list[int]:
    mask = bytearray(b"\x01") * (limit + 1)
    mask[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if mask[p]:
            first = p * p
            mask[first : limit + 1 : p] = b"\x00" * (((limit - first) // p) + 1)
    return [p for p in range(2, limit + 1) if mask[p]]


def divisors_small(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def branch_and_forms(t: int) -> tuple[str, dict[int, tuple[int, int]]]:
    n = W * t
    forms = {k: (k, n // k - 1) for k in (1, 2, 3, 4, 6, 12)}
    if t % 2 == 0:
        branch = "even_t"
        forms[8] = (8, n // 8 - 1)
        forms[24] = (24, n // 24 - 1)
    elif t % 8 == 3:
        branch = "odd_t_3_mod_8"
        forms[8] = (16, (n - 8) // 16)
        forms[24] = (96, (n - 24) // 96)
    else:
        raise ValueError("A fixed-rejected multiplier reached the form stage")
    for k, (base, q) in forms.items():
        if base * q != n - k or q <= 1 or math.gcd(base, q) != 1:
            raise ArithmeticError("Invalid exact cofactor decomposition")
    return branch, forms


def factor_divisor(q: int, factor_binary: str) -> tuple[int | None, dict]:
    command = [factor_binary, str(q)]
    started = time.monotonic()
    try:
        result = subprocess.run(
            command, capture_output=True, text=True, timeout=FACTOR_TIMEOUT_SECONDS
        )
    except subprocess.TimeoutExpired:
        return None, {
            "argv": command,
            "timeout_seconds": FACTOR_TIMEOUT_SECONDS,
            "elapsed_seconds": time.monotonic() - started,
            "status": "TIMEOUT_NO_CERTIFICATE",
        }
    trace = {
        "argv": command,
        "exit_code": result.returncode,
        "elapsed_seconds": time.monotonic() - started,
        "stdout": result.stdout,
        "stderr": result.stderr,
    }
    if result.returncode != 0 or ":" not in result.stdout:
        trace["status"] = "NO_CERTIFICATE"
        return None, trace
    try:
        factors = [int(x) for x in result.stdout.split(":", 1)[1].split()]
    except ValueError:
        trace["status"] = "INVALID_FACTOR_OUTPUT"
        return None, trace
    # No primality assertion about these factors is needed or trusted.
    if not factors or math.prod(factors) != q:
        trace["status"] = "INVALID_FACTOR_PRODUCT"
        return None, trace
    proper = [d for d in factors if 1 < d < q and q % d == 0]
    if not proper:
        trace["status"] = "NO_PROPER_DIVISOR"
        return None, trace
    trace["status"] = "EXACT_PROPER_DIVISOR"
    return min(proper), trace


def direct_divisor_certificate(n: int, k: int, base: int, q: int, d: int) -> dict | None:
    m = n - k
    if base * q != m or not 1 < d < q or q % d:
        return None
    h = {1, d, q // d, q}
    divisors = sorted({a * x for a in divisors_small(base) for x in h})
    if len(divisors) <= k + 2:
        return None
    if any(x <= 0 or m % x for x in divisors):
        raise ArithmeticError("Invalid generated divisor certificate")
    return {
        "kind": "EXPLICIT_DIVISORS",
        "shift": k,
        "predecessor": str(m),
        "base": base,
        "cofactor": str(q),
        "proper_divisor": str(d),
        "divisors": [str(x) for x in divisors],
        "divisor_count": len(divisors),
        "budget": k + 2,
        "all_divisions_checked": True,
    }


def inspect_candidate(index: int, factor_binary: str) -> dict:
    t = T_START + index
    n = W * t
    branch, forms = branch_and_forms(t)
    record = {"index": index, "t": str(t), "n": str(n), "branch": branch}
    probable = {}
    # Every tested cofactor here exceeds 2**64. These labels remain exploratory.
    for k in FORM_TEST_ORDER:
        base, q = forms[k]
        probable[str(k)] = {
            "base": base,
            "cofactor": str(q),
            "sympy_isprime": bool(sympy.isprime(q)),
            "primality_certified": False,
        }
    record["exploratory_cofactor_tests"] = probable
    traces = []
    for k in FORM_TEST_ORDER:
        if probable[str(k)]["sympy_isprime"]:
            continue
        base, q = forms[k]
        divisor, trace = factor_divisor(q, factor_binary)
        trace["shift"] = k
        traces.append(trace)
        if divisor is None:
            continue
        certificate = direct_divisor_certificate(n, k, base, q, divisor)
        if certificate is not None:
            record["status"] = "EXACTLY_REJECTED"
            record["certificate"] = certificate
            record["factor_traces"] = traces
            return record
    record["factor_traces"] = traces
    record["status"] = (
        "ALL_EIGHT_PROBABLE_PRIME_UNCERTIFIED"
        if all(x["sympy_isprime"] for x in probable.values())
        else "UNRESOLVED_NO_DIVISOR_CERTIFICATE"
    )
    return record


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    if (output / "summary.json").exists():
        raise SystemExit("Refusing to overwrite a completed run")
    source = Path(__file__).resolve()
    source_hash = digest(source)
    started_at = utc_now()
    started = time.monotonic()
    n_min = W * T_START
    t_end = T_START + COUNT - 1
    n_max = W * t_end
    primes = [p for p in primes_through(PRIME_BOUND) if math.gcd(p, W) == 1]
    inverse = {p: pow(W, -1, p) for p in primes}
    p_max = max(primes)
    if not (24 * p_max) ** 2 < n_min - 24:
        raise ArithmeticError("Uniform divisor-pair square cutoff failed")
    margins = {str(k): {"tau_k": len(divisors_small(k)), "lower_bound": 4 * len(divisors_small(k)), "budget": k + 2} for k in SHIFTS}
    if not all(x["lower_bound"] > x["budget"] for x in margins.values()):
        raise ArithmeticError("A listed sieve shift has insufficient divisor margin")
    request = {
        "scope": "Only the specified 360360-multiple sample; no global exclusion",
        "W": W, "t_start": str(T_START), "t_end_inclusive": str(t_end),
        "candidate_count": COUNT, "n_min": str(n_min), "n_max": str(n_max),
        "prime_bound": PRIME_BOUND, "largest_test_modulus": p_max,
        "test_modulus_count": len(primes), "shifts_in_order": list(SHIFTS),
        "rule_format": ["test_modulus", "shift", "t_residue", "new_rejections"],
        "rule_residue_formula": "t_residue = shift * inverse(W modulo p) modulo p",
        "rule_seed_recipe": "divisors(k) union {p*d : d in divisors(k)}",
        "rule_pairing": "Each seed divides n-k; its complement is distinct because (k*p)^2<n-k",
        "uniform_square_cutoff": {"left": str((24 * p_max) ** 2), "right": str(n_min - 24), "strict": True},
        "shift_margins": margins,
        "source_sha256": source_hash,
        "probable_prime_tests_are_exploratory": True,
        "formal_lean_verified": False,
    }
    write_json(output / "request.json", request)
    alive = np.ones(COUNT, dtype=np.bool_)
    stages = []
    fixed_rules = [
        {"modulus": 4, "residue": 1, "shift": 8, "known_divisor": 32},
        {"modulus": 8, "residue": 7, "shift": 24, "known_divisor": 192},
    ]
    for rule in fixed_rules:
        modulus, residue = rule["modulus"], rule["residue"]
        start = (residue - T_START) % modulus
        view = alive[start::modulus]
        rejected = int(np.count_nonzero(view))
        view[:] = False
        f, k = rule["known_divisor"], rule["shift"]
        if (W * residue - k) % f or (W * modulus) % f:
            raise ArithmeticError("Fixed class divisibility check failed")
        ds = divisors_small(f)
        if not f * f < n_min - k or not 2 * len(ds) > k + 2:
            raise ArithmeticError("Fixed class divisor bound failed")
        rule.update(new_rejections=rejected, seed_divisors=ds, paired_lower_bound=2 * len(ds), budget=k + 2)
        stages.append({"stage": f"fixed_t_{residue}_mod_{modulus}", "new_rejections": rejected, "remaining": int(np.count_nonzero(alive))})
    write_json(output / "fixed_rules.json", fixed_rules)
    print(json.dumps({"stage": "fixed_classes", "remaining": int(np.count_nonzero(alive))}), flush=True)
    rule_count = 0
    with (output / "sieve_rules.jsonl.gz").open("wb") as raw:
        with gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as gz:
            for k in SHIFTS:
                removed = 0
                for p in primes:
                    residue = (k * inverse[p]) % p
                    start = (residue - T_START) % p
                    view = alive[start::p]
                    rejected = int(np.count_nonzero(view))
                    view[:] = False
                    removed += rejected
                    gz.write((json.dumps([p, k, residue, rejected], separators=(",", ":")) + "\n").encode())
                    rule_count += 1
                stage = {"stage": f"small_moduli_shift_{k}", "new_rejections": removed, "remaining": int(np.count_nonzero(alive))}
                stages.append(stage)
                write_json(output / "stages.json", stages)
                print(json.dumps(stage), flush=True)
    survivor_indices = [int(i) for i in np.flatnonzero(alive)]
    survivors = [{"index": i, "t": str(T_START + i), "n": str(W * (T_START + i))} for i in survivor_indices]
    write_json(output / "sieve_survivors.json", survivors)
    print(json.dumps({"stage": "exact_sieve_complete", "remaining": len(survivors), "rules": rule_count}), flush=True)
    factor_binary = shutil.which("factor")
    if factor_binary is None:
        raise RuntimeError("GNU factor is required for this recorded execution")
    candidate_records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=FACTOR_WORKERS) as pool:
        for j, record in enumerate(pool.map(lambda i: inspect_candidate(i, factor_binary), survivor_indices), 1):
            candidate_records.append(record)
            if j % 10 == 0 or j == len(survivors):
                print(json.dumps({"stage": "candidate_factor_certificates", "processed": j, "total": len(survivors), "exact_rejections": sum(r["status"] == "EXACTLY_REJECTED" for r in candidate_records)}), flush=True)
    with (output / "candidate_records.jsonl").open("w") as stream:
        for record in candidate_records:
            stream.write(json.dumps(record, separators=(",", ":")) + "\n")
    exact_candidates = [r for r in candidate_records if r["status"] == "EXACTLY_REJECTED"]
    remaining = [r for r in candidate_records if r["status"] != "EXACTLY_REJECTED"]
    write_json(output / "remaining_candidates.json", remaining)
    total_sieve_rejections = sum(stage["new_rejections"] for stage in stages)
    if total_sieve_rejections + len(survivors) != COUNT:
        raise ArithmeticError("Sieve stage counts do not partition the sample")
    if len(exact_candidates) + len(remaining) != len(survivors):
        raise ArithmeticError("Candidate statuses do not partition the sieve survivors")
    if source_hash != digest(source):
        raise RuntimeError("Source changed during execution")
    summary = {
        "status": "SAMPLED_INTERVAL_ALL_REJECTED_BY_EXACT_ARITHMETIC" if not remaining else "SAMPLED_INTERVAL_HAS_UNRESOLVED_SURVIVORS",
        "scope": request["scope"], "candidate_count": COUNT,
        "t_start": str(T_START), "t_end_inclusive": str(t_end),
        "n_min": str(n_min), "n_max": str(n_max),
        "fixed_class_rejections": sum(r["new_rejections"] for r in fixed_rules),
        "congruence_rejections_including_fixed": total_sieve_rejections,
        "sieve_survivors": len(survivors), "explicit_divisor_rejections": len(exact_candidates),
        "unresolved_survivors": len(remaining),
        "all_eight_probable_prime_uncertified": sum(r["status"] == "ALL_EIGHT_PROBABLE_PRIME_UNCERTIFIED" for r in remaining),
        "sieve_rule_count": rule_count, "stages": stages,
        "full_root_proved": False, "formal_lean_verified": False,
        "independently_replayed": False,
        "probable_primality_never_used_as_a_rejection_certificate": True,
    }
    write_json(output / "summary.json", summary)
    version = subprocess.run([factor_binary, "--version"], capture_output=True, text=True, timeout=2).stdout.splitlines()[0]
    receipt = {
        "started_at": started_at, "completed_at": utc_now(),
        "elapsed_seconds": time.monotonic() - started,
        "argv": [sys.executable, str(source), "--output-dir", str(output)],
        "source_sha256": source_hash, "source_unchanged": True, "exit_code": 0,
        "python_version": platform.python_version(), "numpy_version": np.__version__,
        "sympy_version": sympy.__version__, "factor_version": version,
        "factor_timeout_seconds": FACTOR_TIMEOUT_SECONDS, "factor_workers": FACTOR_WORKERS,
        "scope": request["scope"], "formal_lean_verified": False,
    }
    write_json(output / "receipt.json", receipt)
    manifest = []
    for path in sorted(output.iterdir()):
        if path.is_file() and path.name != "SHA256SUMS":
            manifest.append(f"{digest(path)}  {path.name}")
    (output / "SHA256SUMS").write_text("\n".join(manifest) + "\n")
    print(json.dumps({"stage": "complete", "status": summary["status"], "remaining": len(remaining), "elapsed_seconds": receipt["elapsed_seconds"]}), flush=True)


if __name__ == "__main__":
    main()
