#!/usr/bin/env python3
"""Bounded exploratory unitary-perfect completion search; this is not a Lean proof.

All residuals are signed prime valuations of A/B in
    A * product(p+1) = B * product(p).
Only SymPy's deterministic isprime range n < 2**64 is accepted. Unresolved
factorization and larger prime-like cofactors produce INCONCLUSIVE, never rejection.
Run in resumable wall-time batches of at most 50 seconds.
"""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
from itertools import combinations
import json
import math
import multiprocessing as mp
import os
from pathlib import Path
import sys
import time
from typing import Any

import sympy

SCHEMA_VERSION = 1
PRIME_LIMIT = 1 << 64
KNOWN = {
    (1, 1): 6,
    (2, 1): 60,
    (1, 9): 90,
    (6, 1): 87360,
    (18, 625): 146361946186458562560000,
}
STATUS_CODES = {"F": "FOUND", "R": "REJECTED", "I": "INCONCLUSIVE"}


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def source_hash() -> str:
    return hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


def write_json(path: Path, value: Any) -> None:
    temp = path.with_name(path.name + ".tmp")
    with temp.open("w") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temp, path)


def read_json(path: Path, default: Any) -> Any:
    return json.loads(path.read_text()) if path.exists() else default


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    """Repair only a final interrupted write; reject corruption in the middle."""
    if not path.exists():
        return []
    rows = []
    with path.open("r+b") as stream:
        while True:
            start = stream.tell()
            line = stream.readline()
            if not line:
                break
            try:
                rows.append(json.loads(line))
            except (json.JSONDecodeError, UnicodeDecodeError):
                if stream.read():
                    raise RuntimeError(f"Invalid nonfinal JSONL record in {path}")
                stream.truncate(start)
                break
    return rows


def append_jsonl(path: Path, row: dict[str, Any]) -> None:
    with path.open("a") as stream:
        stream.write(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n")
        stream.flush()
        os.fsync(stream.fileno())


class YieldBatch(Exception):
    """The global batch deadline is near; do not classify the unfinished case."""


def check_deadline(deadline: float, reserve: float = 0.4) -> None:
    if time.monotonic() + reserve >= deadline:
        raise YieldBatch


def _factor_worker(connection: Any) -> None:
    while True:
        try:
            request = connection.recv()
        except EOFError:
            return
        if request is None:
            return
        n, limit = request
        started = time.monotonic()
        try:
            raw = sympy.factorint(n, limit=limit, use_ecm=False)
            connection.send({
                "factors": [[int(p), int(e)] for p, e in raw.items()],
                "elapsed_seconds": time.monotonic() - started,
                "error": None,
            })
        except BaseException as exc:
            connection.send({
                "factors": [[n, 1]],
                "elapsed_seconds": time.monotonic() - started,
                "error": type(exc).__name__ + ": " + str(exc),
            })


def classify_factors(n: int, factors: list[list[int]]) -> dict[str, Any]:
    """Check exact reconstruction and certify every claimed prime independently."""
    if n < 1:
        raise ValueError("Factorization input must be positive")
    reconstruction = 1
    certified: Counter[int] = Counter()
    unresolved = []
    normalized = []
    for p, e in factors:
        p, e = int(p), int(e)
        if p < 2 or e < 1:
            raise RuntimeError("Invalid factor or exponent returned by factorizer")
        reconstruction *= p ** e
        normalized.append([str(p), e])
        if p >= PRIME_LIMIT:
            unresolved.append({"factor": str(p), "exponent": e,
                               "reason": "UNVERIFIED_COFACTOR_GE_2_POW_64"})
        elif sympy.isprime(p):
            certified[p] += e
        else:
            unresolved.append({"factor": str(p), "exponent": e,
                               "reason": "UNFACTORED_COMPOSITE"})
    if reconstruction != n:
        raise RuntimeError("Factorization does not reconstruct the input exactly")
    return {
        "n": str(n),
        "factors": sorted(normalized, key=lambda item: int(item[0])),
        "certified_prime_valuations": {str(p): e for p, e in sorted(certified.items())},
        "unresolved_factors": unresolved,
        "complete": not unresolved,
        "exact_reconstruction": True,
    }


class FactorCache:
    def __init__(self, directory: Path, limit: int, timeout: float):
        self.path = directory / "factor_cache.jsonl"
        self.limit = limit
        self.timeout = timeout
        self.records: dict[int, dict[str, Any]] = {}
        for row in read_jsonl(self.path):
            n = int(row["n"])
            checked = classify_factors(n, [[int(p), int(e)] for p, e in row["factors"]])
            row.update(checked)
            self.records[n] = row
        self.process = None
        self.connection = None
        self.worker_started = 0.0

    def close(self) -> None:
        if self.connection is not None:
            self.connection.close()
            self.connection = None
        if self.process is not None:
            self.process.terminate()
            self.process.join(0.3)
            if self.process.is_alive():
                self.process.kill()
                self.process.join(0.3)
            self.process = None

    def _start(self) -> None:
        # The entire controlling batch is <=50s. Also replace a persistent worker
        # before its lifetime reaches 40s, independent of per-factor timeout.
        if (self.process is not None and self.process.is_alive()
                and time.monotonic() - self.worker_started < 40):
            return
        self.close()
        context = mp.get_context("fork" if os.name == "posix" else "spawn")
        self.connection, child = context.Pipe()
        self.process = context.Process(target=_factor_worker, args=(child,), daemon=True)
        self.process.start()
        child.close()
        self.worker_started = time.monotonic()

    def factor(self, n: int, deadline: float) -> dict[str, Any]:
        n = int(n)
        check_deadline(deadline)
        if n in self.records:
            record = self.records[n]
            attempt = record["attempt"]
            if record["complete"] or (
                attempt["factor_limit"] >= self.limit
                and attempt["timeout_seconds"] >= self.timeout
            ):
                return record
        started = time.monotonic()
        error = None
        if n == 1:
            factors = []
            method = "unit"
        elif n < PRIME_LIMIT and sympy.isprime(n):
            factors = [[n, 1]]
            method = "deterministic_isprime_lt_2_pow_64"
        else:
            check_deadline(deadline, self.timeout + 1.0)
            self._start()
            self.connection.send((n, self.limit))
            if self.connection.poll(self.timeout):
                try:
                    reply = self.connection.recv()
                except EOFError:
                    reply = {"factors": [[n, 1]], "error": "FACTOR_WORKER_EOF"}
                factors, error = reply["factors"], reply["error"]
                method = "sympy.factorint_limited_no_ecm"
            else:
                self.close()
                factors = [[n, 1]]
                error = "FACTOR_TIMEOUT"
                method = "timed_out_limited_factorint"
        record = classify_factors(n, factors)
        record["attempt"] = {
            "timestamp_utc": utc_now(), "factor_limit": self.limit,
            "timeout_seconds": self.timeout, "sympy_version": sympy.__version__,
            "method": method, "error": error,
            "elapsed_seconds": round(time.monotonic() - started, 6),
        }
        self.records[n] = record
        append_jsonl(self.path, record)
        return record


def valuations(record: dict[str, Any]) -> dict[int, int]:
    return {int(p): int(e) for p, e in record["certified_prime_valuations"].items()}


def reduced_map(mapping: dict[int, int]) -> dict[int, int]:
    return {p: e for p, e in mapping.items() if e}


def residual_integers(mapping: dict[int, int]) -> tuple[int, int]:
    a, b = 1, 1
    for p, e in mapping.items():
        if e > 0:
            a *= p ** e
        else:
            b *= p ** (-e)
    if math.gcd(a, b) != 1:
        raise RuntimeError("Signed valuation map is not reduced")
    return a, b


def serialize_map(mapping: dict[int, int]) -> dict[str, int]:
    return {str(p): e for p, e in sorted(mapping.items()) if e}


def solve_residual(mapping: dict[int, int], forbidden: set[int],
                   cache: FactorCache, deadline: float) -> dict[str, Any]:
    """Forced descending-prime solver, conditional on certified input factors."""
    state = reduced_map(dict(mapping))
    initial_a, initial_b = residual_integers(state)
    selected: list[int] = []
    trace = []
    previous_prime = None

    def finish(status: str, reason: str, **extra: Any) -> dict[str, Any]:
        a, b = residual_integers(state)
        return {
            "status": status, "reason": reason, "selected_primes": [str(p) for p in selected],
            "step_count": len(selected), "initial_A": str(initial_a), "initial_B": str(initial_b),
            "terminal_A": str(a), "terminal_B": str(b),
            "terminal_signed_valuations": serialize_map(state), "trace": trace, **extra,
        }

    while True:
        check_deadline(deadline)
        positive = {p: e for p, e in state.items() if e > 0}
        if not positive:
            if state:
                return finish("REJECTED", "UNIT_NUMERATOR_NONUNIT_DENOMINATOR")
            answer = finish("FOUND", "EXACT_EMPTY_RESIDUAL")
            lhs = initial_a * math.prod(p + 1 for p in selected)
            rhs = initial_b * math.prod(selected)
            if lhs != rhs or len(selected) != len(set(selected)):
                raise RuntimeError("Successful residual does not replay exactly")
            answer["exact_initial_balance_replay"] = True
            return answer
        if positive.get(2, 0):
            return finish("REJECTED", "EVEN_REDUCED_NUMERATOR", witness_prime="2")
        for p in sorted(positive):
            if positive[p] > 1:
                return finish("REJECTED", "SQUARE_IN_REDUCED_NUMERATOR",
                              witness_prime=str(p), witness_exponent=positive[p])
            if p in forbidden or p in selected:
                return finish("REJECTED", "FORBIDDEN_PRIME_IN_REDUCED_NUMERATOR",
                              witness_prime=str(p), witness_exponent=positive[p])
        p = max(positive)
        if previous_prime is not None and p >= previous_prime:
            raise RuntimeError("Largest-prime descent invariant failed")
        successor = cache.factor(p + 1, deadline)
        if not successor["complete"]:
            return finish("INCONCLUSIVE", "SUCCESSOR_FACTORIZATION_INCOMPLETE",
                          pending_prime=str(p), factor_inputs=[str(p + 1)],
                          unresolved_factors=successor["unresolved_factors"])
        before_a, before_b = residual_integers(state)
        before = serialize_map(state)
        state[p] -= 1
        for q, e in valuations(successor).items():
            if q != 2 and q >= p:
                raise RuntimeError("Odd successor factor is not smaller than its prime")
            state[q] = state.get(q, 0) + e
        state = reduced_map(state)
        after_a, after_b = residual_integers(state)
        raw_a, raw_b = (before_a // p) * (p + 1), before_b
        divisor = math.gcd(raw_a, raw_b)
        if before_a % p or (after_a, after_b) != (raw_a // divisor, raw_b // divisor):
            raise RuntimeError("Valuation update failed exact gcd reconstruction")
        trace.append({
            "forced_prime": str(p), "before": before, "after": serialize_map(state),
            "successor_factor_input": str(p + 1), "canceled_gcd": str(divisor),
        })
        selected.append(p)
        previous_prime = p


def core_value(components: list[tuple[int, int]]) -> int:
    return math.prod(p ** e for p, e in components)


def prepare_core(components: list[tuple[int, int]], cache: FactorCache,
                 deadline: float) -> dict[str, Any]:
    c = core_value(components)
    support = dict(components)
    if len(support) != len(components) or any(
        p == 2 or p >= PRIME_LIMIT or not sympy.isprime(p) or e < 2 for p, e in components
    ):
        raise ValueError("Invalid fixed repeated background")
    d = math.prod(p ** e + 1 for p, e in components)
    known: Counter[int] = Counter()
    unresolved = []
    factor_inputs = []
    for p, e in components:
        n = p ** e + 1
        record = cache.factor(n, deadline)
        factor_inputs.append(str(n))
        known.update(valuations(record))
        unresolved.extend(record["unresolved_factors"])
    base = {
        "c": str(c), "components": [[str(p), e] for p, e in components], "D": str(d),
        "successor_factor_inputs": factor_inputs,
        "known_D_prime_valuations": serialize_map(dict(known)),
    }
    # These obstructions use only certified divisor information, so they remain
    # sound even if a different factor of D has not been completely resolved.
    for p in sorted(known):
        if p == 2:
            continue
        budget = support.get(p, 1)
        if known[p] > budget:
            return {**base, "status": "PRESCREEN_REJECTED",
                    "reason": "BACKGROUND_REPEATED_BUDGET" if p in support else "BACKGROUND_OUTSIDE_SQUARE",
                    "witness_prime": str(p), "certified_D_valuation_at_least": known[p],
                    "maximum_denominator_valuation": budget}
    if unresolved:
        return {**base, "status": "INCONCLUSIVE", "reason": "BACKGROUND_FACTORIZATION_INCOMPLETE",
                "unresolved_factors": unresolved}
    if math.prod(p ** e for p, e in known.items()) != d:
        raise RuntimeError("Background successor factors fail reconstruction")
    return {**base, "status": "READY", "reason": "CERTIFIED_BACKGROUND_FACTORIZATION"}


def replay_candidate(a: int, components: list[tuple[int, int]], selected: list[int]) -> dict[str, Any]:
    """Independent of residual updates: reconstruct maximal prime powers and sigma*."""
    if a < 1 or len(selected) != len(set(selected)):
        raise RuntimeError("Invalid candidate multiplicities")
    support = {p for p, _ in components}
    if any(p in support or p == 2 or p >= PRIME_LIMIT or not sympy.isprime(p) for p in selected):
        raise RuntimeError("Candidate simple primes are not certified and disjoint")
    factors = {2: a, **dict(components), **{p: 1 for p in selected}}
    n = math.prod(p ** e for p, e in factors.items())
    sigma = math.prod(p ** e + 1 for p, e in factors.items())
    if sigma != 2 * n:
        raise RuntimeError("Independent sigma-star replay failed")
    return {
        "n": str(n), "sigma_star": str(sigma), "twice_n": str(2 * n),
        "prime_power_factorization": serialize_map(factors),
        "all_prime_factors_deterministically_certified": True,
        "distinct_prime_support": True, "exact_sigma_star_replay": True,
    }


def solve_pair(a: int, core: dict[str, Any], cache: FactorCache,
               deadline: float) -> dict[str, Any]:
    c = int(core["c"])
    base = {"case_id": f"{a}:{c}", "a": a, "c": str(c), "root_proved": False}
    if core["status"] == "PRESCREEN_REJECTED":
        return {**base, "status": "REJECTED", "reason": core["reason"], "step_count": 0,
                "certificate": core}
    if core["status"] != "READY":
        return {**base, "status": "INCONCLUSIVE", "reason": core["reason"], "step_count": 0,
                "certificate": core}
    seed = 2 ** a + 1
    seed_factors = cache.factor(seed, deadline)
    if not seed_factors["complete"]:
        return {**base, "status": "INCONCLUSIVE", "reason": "BINARY_SEED_FACTORIZATION_INCOMPLETE",
                "step_count": 0, "factor_inputs": [str(seed)],
                "unresolved_factors": seed_factors["unresolved_factors"]}
    mapping = valuations(seed_factors)
    for p, e in core["known_D_prime_valuations"].items():
        p = int(p)
        mapping[p] = mapping.get(p, 0) + e
    mapping[2] = mapping.get(2, 0) - (a + 1)
    components = [(int(p), e) for p, e in core["components"]]
    for p, e in components:
        mapping[p] = mapping.get(p, 0) - e
    numerator, denominator = residual_integers(reduced_map(mapping))
    raw_a, raw_b = seed * int(core["D"]), 2 ** (a + 1) * c
    divisor = math.gcd(raw_a, raw_b)
    if (numerator, denominator) != (raw_a // divisor, raw_b // divisor):
        raise RuntimeError("Initial coefficient reconstruction failed")
    result = {**base, **solve_residual(mapping, {p for p, _ in components}, cache, deadline)}
    result["initial_gcd"] = str(divisor)
    if result["status"] == "FOUND":
        result["verification"] = replay_candidate(a, components, [int(p) for p in result["selected_primes"]])
        result["known_control_match"] = KNOWN.get((a, c)) == int(result["verification"]["n"])
    return result


def run_validation(cache: FactorCache, deadline: float, directory: Path) -> dict[str, Any]:
    path = directory / "validation.json"
    existing = read_json(path, {})
    if existing.get("program_sha256") == source_hash() and existing.get("status") == "PASS":
        return existing
    # Exhaustive small oracle. For each A, any odd-prime solution has max prime <=A.
    # Enumerate every such subset using Fraction, independently of the solver.
    oracle_cases = 0
    for a_coeff in range(1, 16):
        primes = [p for p in range(3, a_coeff + 1) if sympy.isprime(p)]
        abundances: dict[Fraction, set[int]] = {}
        for mask in range(1 << len(primes)):
            selected = {p for i, p in enumerate(primes) if mask & (1 << i)}
            value = math.prod((Fraction(p + 1, p) for p in selected), start=Fraction(1))
            abundances[value] = selected
        for b_coeff in range(1, 33):
            mapping = valuations(cache.factor(a_coeff, deadline))
            for p, e in valuations(cache.factor(b_coeff, deadline)).items():
                mapping[p] = mapping.get(p, 0) - e
            actual = solve_residual(mapping, set(), cache, deadline)
            expected = abundances.get(Fraction(b_coeff, a_coeff))
            if expected is None:
                assert actual["status"] == "REJECTED", (a_coeff, b_coeff, actual)
            else:
                assert actual["status"] == "FOUND", (a_coeff, b_coeff, actual)
                assert set(map(int, actual["selected_primes"])) == expected
            oracle_cases += 1
    # The factorizer's prime-like large cofactor must never be accepted as certified.
    large = classify_factors(2 ** 89 - 1, [[2 ** 89 - 1, 1]])
    assert not large["complete"] and large["unresolved_factors"][0]["reason"] == "UNVERIFIED_COFACTOR_GE_2_POW_64"
    partial = classify_factors(1000003 * 1000033, [[1000003 * 1000033, 1]])
    assert not partial["complete"] and partial["unresolved_factors"][0]["reason"] == "UNFACTORED_COMPOSITE"
    controls = []
    for (a, c), expected_n in KNOWN.items():
        components = [] if c == 1 else ([(3, 2)] if c == 9 else [(5, 4)])
        result = solve_pair(a, prepare_core(components, cache, deadline), cache, deadline)
        assert result["status"] == "FOUND" and int(result["verification"]["n"]) == expected_n
        # Independently factor the resulting integer again, then recompute sigma*.
        refactor = cache.factor(expected_n, deadline)
        assert refactor["complete"]
        assert refactor["certified_prime_valuations"] == result["verification"]["prime_power_factorization"]
        sigma = math.prod(p ** e + 1 for p, e in valuations(refactor).items())
        assert sigma == 2 * expected_n
        result["independent_refactorization_replay"] = {
            "factor_input": str(expected_n), "complete": True, "sigma_star": str(sigma), "passed": True}
        controls.append(result)
    validation = {
        "status": "PASS", "completed_utc": utc_now(), "program_sha256": source_hash(),
        "small_exhaustive_oracle": {"A_min": 1, "A_max": 15, "B_min": 1, "B_max": 32,
                                     "cases": oracle_cases, "passed": True},
        "large_uncertified_cofactor_rejected_as_inconclusive": True,
        "partial_composite_factorization_rejected_as_inconclusive": True,
        "known_controls": controls, "lean_proof": False,
    }
    write_json(path, validation)
    return validation


def enumerate_cores(config: dict[str, Any]) -> list[list[tuple[int, int]]]:
    primes = [p for p in range(3, config["base_max"] + 1) if sympy.isprime(p)]
    terms = [(p, e) for p in primes for e in range(config["exponent_min"], config["exponent_max"] + 1)
             if p ** e <= config["core_limit"]]
    cores = [[]] + [[term] for term in terms]
    cores += [[left, right] for left, right in combinations(terms, 2)
              if left[0] < right[0] and core_value([left, right]) <= config["core_limit"]]
    return sorted(cores, key=core_value)


def summarize(directory: Path, config: dict[str, Any], total_cores: int) -> dict[str, Any]:
    rows = read_jsonl(directory / "core_results.jsonl")
    progress = read_json(directory / "progress.json", {})
    completed = {row["c"] for row in rows}
    active = progress.get("active_core")
    if active and active["core"]["c"] not in completed:
        rows = rows + [active]
    counts: Counter[str] = Counter()
    reasons: Counter[str] = Counter()
    prescreen: Counter[str] = Counter()
    pairs = 0
    for row in rows:
        core = row["core"]
        if "all_exponents" in row:
            count = row["all_exponents"]["max"] - row["all_exponents"]["min"] + 1
            status = row["all_exponents"]["status"]
            counts[status] += count
            reasons[row["all_exponents"]["reason"]] += count
            pairs += count
            if core["status"] == "PRESCREEN_REJECTED":
                prescreen[core["reason"]] += 1
        else:
            for status, reason, _steps in row["cases"].values():
                counts[STATUS_CODES[status]] += 1
                reasons[reason] += 1
                pairs += 1
    candidates = read_jsonl(directory / "candidates.jsonl")
    unknowns = read_jsonl(directory / "unknowns.jsonl")
    factors = read_jsonl(directory / "factor_cache.jsonl")
    distinct_factors = {entry["n"]: entry for entry in factors}
    total_pairs = total_cores * config["a_max"]
    answer = {
        "schema_version": SCHEMA_VERSION, "updated_utc": utc_now(),
        "program_sha256": source_hash(), "limits": config,
        "total_cores": total_cores, "total_parameter_pairs": total_pairs,
        "completed_cores": len(completed), "classified_parameter_pairs": pairs,
        "pending_parameter_pairs": total_pairs - pairs,
        "status": "COMPLETE_BOUNDED_GRID" if len(completed) == total_cores else "PARTIAL_RESUMABLE",
        "outcome_counts": dict(counts), "reason_counts": dict(reasons),
        "prescreen_rejected_core_counts": dict(prescreen),
        "all_found_candidates": [{"a": row["a"], "c": row["c"], "n": row["verification"]["n"],
                                  "known_control_match": row["known_control_match"]} for row in candidates],
        "unknown_records": len(unknowns),
        "factor_cache_unique_inputs": len(distinct_factors),
        "factor_cache_complete_inputs": sum(row["complete"] for row in distinct_factors.values()),
        "factor_cache_incomplete_inputs": sum(not row["complete"] for row in distinct_factors.values()),
        "root_complete": False, "lean_verification_of_search": False,
        "novelty_claim": False,
        "scope": "Only the explicit finite grid; INCONCLUSIVE is not an exclusion. No bound outside the grid is asserted.",
    }
    write_json(directory / "summary.json", answer)
    return answer


def run_grid(directory: Path, config: dict[str, Any], cache: FactorCache,
             deadline: float) -> dict[str, Any]:
    cores = enumerate_cores(config)
    manifest_path = directory / "manifest.json"
    manifest = read_json(manifest_path, {})
    if manifest:
        if manifest["limits"] != config or manifest["program_sha256"] != source_hash():
            raise RuntimeError("Resume requires the identical program and limits; use a new output directory")
    else:
        manifest = {
            "schema_version": SCHEMA_VERSION, "created_utc": utc_now(), "program_sha256": source_hash(),
            "python_version": sys.version, "sympy_version": sympy.__version__, "limits": config,
            "total_cores": len(cores), "total_parameter_pairs": len(cores) * config["a_max"],
            "core_order": "Increasing exact integer c; distinct prime bases in two-component cores",
            "big_integer_encoding": "Decimal strings for n, c, D, primes, and reconstructed coefficients",
            "case_encoding": "cases[a] = [F|R|I, reason, forced_prime_count]",
            "status_codes": STATUS_CODES,
            "primality_policy": "Accept only independently checked sympy.isprime(p) with p < 2^64; no large-prime certificates implemented",
            "factorization_policy": "Limited factorint with ECM disabled; exact reconstruction checked; wall-time timeout yields INCONCLUSIVE",
            "worker_lifetime_limit_seconds": 40, "controller_batch_limit_seconds": 50,
            "root_complete": False, "lean_proof": False, "novelty_claim": False,
        }
        write_json(manifest_path, manifest)
    completed = {row["c"] for row in read_jsonl(directory / "core_results.jsonl")}
    progress = read_json(directory / "progress.json", {})
    active = progress.get("active_core")
    candidate_ids = {row["case_id"] for row in read_jsonl(directory / "candidates.jsonl")}
    unknown_ids = {row["case_id"] for row in read_jsonl(directory / "unknowns.jsonl")}
    examples = read_json(directory / "rejection_examples.json", {})

    def keep_example(result: dict[str, Any]) -> None:
        bucket = examples.setdefault(result["reason"], [])
        if len(bucket) < 3 and not any(row.get("case_id") == result.get("case_id") for row in bucket):
            bucket.append(result)

    try:
        for components in cores:
            check_deadline(deadline, 1.0)
            c = str(core_value(components))
            if c in completed:
                continue
            if active is None or active["core"]["c"] != c:
                core = prepare_core(components, cache, deadline)
                active = {"c": c, "core": core, "cases": {}}
            core = active["core"]
            if core["status"] != "READY":
                status = "REJECTED" if core["status"] == "PRESCREEN_REJECTED" else "INCONCLUSIVE"
                active.pop("cases", None)
                active["all_exponents"] = {"min": 1, "max": config["a_max"],
                                           "status": status, "reason": core["reason"]}
                certificate = {"case_id": f"all_a:{c}", "c": c,
                               "a_range": [1, config["a_max"]], "status": status,
                               "reason": core["reason"], "certificate": core}
                if status == "REJECTED":
                    keep_example(certificate)
                elif certificate["case_id"] not in unknown_ids:
                    append_jsonl(directory / "unknowns.jsonl", certificate)
                    unknown_ids.add(certificate["case_id"])
            else:
                for a in range(1, config["a_max"] + 1):
                    if str(a) in active["cases"]:
                        continue
                    check_deadline(deadline, 1.0)
                    result = solve_pair(a, core, cache, deadline)
                    status = result["status"]
                    if status == "FOUND" and result["case_id"] not in candidate_ids:
                        append_jsonl(directory / "candidates.jsonl", result)
                        candidate_ids.add(result["case_id"])
                    elif status == "INCONCLUSIVE" and result["case_id"] not in unknown_ids:
                        append_jsonl(directory / "unknowns.jsonl", result)
                        unknown_ids.add(result["case_id"])
                    elif status == "REJECTED":
                        keep_example(result)
                    active["cases"][str(a)] = [status[0], result["reason"], result["step_count"]]
                    if a % 8 == 0:
                        write_json(directory / "progress.json", {"active_core": active, "updated_utc": utc_now()})
            append_jsonl(directory / "core_results.jsonl", active)
            completed.add(c)
            active = None
            if len(completed) % 25 == 0:
                write_json(directory / "progress.json", {"active_core": None, "updated_utc": utc_now()})
                write_json(directory / "rejection_examples.json", examples)
    except YieldBatch:
        pass
    finally:
        write_json(directory / "progress.json", {"active_core": active, "updated_utc": utc_now()})
        write_json(directory / "rejection_examples.json", examples)
    return summarize(directory, config, len(cores))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).with_name("completion_results"))
    parser.add_argument("--mode", choices=["validate", "run", "summarize"], default="run")
    parser.add_argument("--max-seconds", type=float, default=45)
    parser.add_argument("--factor-limit", type=int, default=10000)
    parser.add_argument("--factor-seconds", type=float, default=2)
    parser.add_argument("--a-max", type=int, default=72)
    parser.add_argument("--base-max", type=int, default=31)
    parser.add_argument("--exponent-min", type=int, default=2)
    parser.add_argument("--exponent-max", type=int, default=8)
    parser.add_argument("--core-limit", type=int, default=10 ** 10)
    args = parser.parse_args()
    if not (2 <= args.max_seconds <= 50 and 0 < args.factor_seconds <= 5):
        parser.error("Require 2<=max-seconds<=50 and 0<factor-seconds<=5")
    if args.factor_limit < 2 or args.a_max < 1 or args.exponent_min < 2 or args.exponent_max < args.exponent_min:
        parser.error("Invalid search bounds")
    directory = args.output_dir.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    config = {"a_min": 1, "a_max": args.a_max, "base_max": args.base_max,
              "exponent_min": args.exponent_min, "exponent_max": args.exponent_max,
              "core_limit": args.core_limit, "max_distinct_repeated_bases": 2,
              "factor_limit": args.factor_limit, "factor_timeout_seconds": args.factor_seconds,
              "accepted_prime_exclusive_upper_bound": str(PRIME_LIMIT)}
    started = time.monotonic()
    deadline = started + args.max_seconds - 1.0
    if args.mode == "summarize":
        print(json.dumps(summarize(directory, config, len(enumerate_cores(config))), indent=2))
        return 0
    cache = FactorCache(directory, args.factor_limit, args.factor_seconds)
    batch = {"started_utc": utc_now(), "program_sha256": source_hash(), "mode": args.mode}
    try:
        validation = run_validation(cache, deadline, directory)
        if args.mode == "validate":
            result = {"status": validation["status"], "oracle_cases": 480,
                      "known_controls": len(validation["known_controls"])}
        else:
            result = run_grid(directory, config, cache, deadline)
        batch["result_status"] = result["status"]
        print(json.dumps(result, indent=2))
    except YieldBatch:
        batch["result_status"] = "VALIDATION_BATCH_YIELDED"
        print(json.dumps({"status": "VALIDATION_BATCH_YIELDED", "resume": "Repeat the same command"}))
    except BaseException as exc:
        batch["result_status"] = "ERROR"
        batch["error_type"] = type(exc).__name__
        batch["error_message"] = str(exc)
        raise
    finally:
        cache.close()
        batch["finished_utc"] = utc_now()
        batch["elapsed_seconds"] = round(time.monotonic() - started, 6)
        append_jsonl(directory / "batches.jsonl", batch)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
