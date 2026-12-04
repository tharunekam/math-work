#!/usr/bin/env python3
"""Third bounded runner: thirteen residue-shift filters and eight cofactor tests.

Each chunk is a complete, losslessly compressed integer-certificate archive.
This derives from the frozen run_chunks.py, SHA-256
87e22c2f936971213ad30ae70f4e8c073ae2786a3f9b9ce4b73dc358e196d8af.
The five added shifts are used only for valid paired-divisor residue
certificates; the eight exploratory cofactor tests remain unchanged.
The original run_search.py supplies only arithmetic helpers; its global
T_START and inspect_candidate are never used by this runner.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import gzip
import hashlib
import io
import json
import math
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tarfile
import time

import numpy as np
import sympy

import run_search as core


def json_bytes(value: object) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def atomic_json(path: Path, value: object) -> None:
    temporary = path.with_name(path.name + ".partial")
    temporary.write_bytes(json_bytes(value))
    temporary.replace(path)


def inspect_candidate(index: int, t_start: int, factor_binary: str) -> dict:
    t = t_start + index
    n = core.W * t
    branch, forms = core.branch_and_forms(t)
    record = {"index": index, "t": str(t), "n": str(n), "branch": branch}
    probable = {}
    for k in core.FORM_TEST_ORDER:
        base, q = forms[k]
        probable[str(k)] = {
            "base": base,
            "cofactor": str(q),
            "sympy_isprime": bool(sympy.isprime(q)),
            "primality_certified": False,
        }
    record["exploratory_cofactor_tests"] = probable
    traces = []
    for k in core.FORM_TEST_ORDER:
        if probable[str(k)]["sympy_isprime"]:
            continue
        base, q = forms[k]
        divisor, trace = core.factor_divisor(q, factor_binary)
        trace["shift"] = k
        traces.append(trace)
        if divisor is None:
            continue
        certificate = core.direct_divisor_certificate(n, k, base, q, divisor)
        if certificate is not None:
            record.update(
                status="EXACTLY_REJECTED",
                certificate=certificate,
                factor_traces=traces,
            )
            return record
    record["factor_traces"] = traces
    record["status"] = (
        "ALL_EIGHT_PROBABLE_PRIME_UNCERTIFIED"
        if all(x["sympy_isprime"] for x in probable.values())
        else "UNRESOLVED_NO_DIVISOR_CERTIFICATE"
    )
    return record


def make_archive(members: dict[str, bytes]) -> bytes:
    manifest = "".join(f"{sha(data)}  {name}\n" for name, data in sorted(members.items()))
    members = {**members, "SHA256SUMS": manifest.encode()}
    buffer = io.BytesIO()
    with gzip.GzipFile(filename="", fileobj=buffer, mode="wb", mtime=0, compresslevel=9) as gz:
        with tarfile.open(fileobj=gz, mode="w") as archive:
            for name, data in sorted(members.items()):
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mtime = 0
                info.mode = 0o644
                archive.addfile(info, io.BytesIO(data))
    # All writers are closed before the bytes are hashed or persisted.
    return buffer.getvalue()


def run_chunk(chunk_index: int, t_start: int, config: dict, binding: dict,
              primes: list[int], inverses: dict[int, int], factor_binary: str) -> tuple[bytes, dict]:
    started = time.monotonic()
    started_at = utc_now()
    count = int(config["chunk_size"])
    shifts = tuple(config["sieve_shifts"])
    t_end = t_start + count - 1
    n_min, n_max = core.W * t_start, core.W * t_end
    p_max = max(primes)
    largest_shift = max(shifts)
    if not (largest_shift * p_max) ** 2 < n_min - largest_shift:
        raise ArithmeticError("Uniform divisor-pair square cutoff failed")
    margins = {
        str(k): {
            "tau_k": len(core.divisors_small(k)),
            "lower_bound": 4 * len(core.divisors_small(k)),
            "budget": k + 2,
        }
        for k in shifts
    }
    if not all(x["lower_bound"] > x["budget"] for x in margins.values()):
        raise ArithmeticError("Insufficient divisor margin")
    request = {
        **binding,
        "chunk_index": chunk_index,
        "scope": config["scope"],
        "W": core.W,
        "t_start": str(t_start), "t_end_inclusive": str(t_end),
        "candidate_count": count, "n_min": str(n_min), "n_max": str(n_max),
        "prime_bound": config["prime_bound"],
        "largest_test_modulus": p_max, "test_modulus_count": len(primes),
        "shifts_in_order": list(shifts),
        "exploratory_cofactor_shifts_in_order": list(core.FORM_TEST_ORDER),
        "rule_format": ["test_modulus", "shift", "t_residue", "new_rejections"],
        "rule_seed_recipe": "divisors(k) union {p*d : d in divisors(k)}",
        "uniform_square_cutoff": {
            "left": str((largest_shift * p_max) ** 2), "right": str(n_min - largest_shift), "strict": True,
        },
        "shift_margins": margins,
        "probable_prime_tests_are_exploratory": True,
        "formal_lean_verified": False,
    }
    alive = np.ones(count, dtype=np.bool_)
    stages = []
    fixed_rules = [
        {"modulus": 4, "residue": 1, "shift": 8, "known_divisor": 32},
        {"modulus": 8, "residue": 7, "shift": 24, "known_divisor": 192},
    ]
    for rule in fixed_rules:
        modulus, residue = rule["modulus"], rule["residue"]
        start = (residue - t_start) % modulus
        view = alive[start::modulus]
        rejected = int(np.count_nonzero(view))
        view[:] = False
        f, k = rule["known_divisor"], rule["shift"]
        ds = core.divisors_small(f)
        if (core.W * residue - k) % f or (core.W * modulus) % f:
            raise ArithmeticError("Fixed class divisibility failed")
        if not f * f < n_min - k or not 2 * len(ds) > k + 2:
            raise ArithmeticError("Fixed divisor bound failed")
        rule.update(new_rejections=rejected, seed_divisors=ds,
                    paired_lower_bound=2 * len(ds), budget=k + 2)
        stages.append({
            "stage": f"fixed_t_{residue}_mod_{modulus}",
            "new_rejections": rejected, "remaining": int(np.count_nonzero(alive)),
        })
    rule_lines = io.BytesIO()
    rule_count = 0
    for k in shifts:
        removed = 0
        for p in primes:
            residue = k * inverses[p] % p
            start = (residue - t_start) % p
            view = alive[start::p]
            rejected = int(np.count_nonzero(view))
            view[:] = False
            removed += rejected
            rule_lines.write((json.dumps([p, k, residue, rejected], separators=(",", ":")) + "\n").encode())
            rule_count += 1
        stages.append({
            "stage": f"small_moduli_shift_{k}",
            "new_rejections": removed, "remaining": int(np.count_nonzero(alive)),
        })
    survivor_indices = [int(i) for i in np.flatnonzero(alive)]
    survivors = [{"index": i, "t": str(t_start + i), "n": str(core.W * (t_start + i))}
                 for i in survivor_indices]
    candidate_records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=core.FACTOR_WORKERS) as pool:
        for record in pool.map(lambda i: inspect_candidate(i, t_start, factor_binary), survivor_indices):
            candidate_records.append(record)
            if record["status"] != "EXACTLY_REJECTED":
                print(json.dumps({
                    "stage": "unresolved_candidate_detected", "chunk_index": chunk_index,
                    "t": record["t"], "n": record["n"], "status": record["status"],
                    "next_action": "Finish this chunk's archive and stop the extension",
                }), flush=True)
    exact = [r for r in candidate_records if r["status"] == "EXACTLY_REJECTED"]
    remaining = [r for r in candidate_records if r["status"] != "EXACTLY_REJECTED"]
    sieve_rejections = sum(s["new_rejections"] for s in stages)
    if sieve_rejections + len(survivors) != count:
        raise ArithmeticError("Sieve counts do not partition this chunk")
    if len(exact) + len(remaining) != len(survivors):
        raise ArithmeticError("Candidate records do not partition survivors")
    summary = {
        **binding,
        "chunk_index": chunk_index,
        "status": "SAMPLED_INTERVAL_ALL_REJECTED_BY_EXACT_ARITHMETIC" if not remaining
                  else "SAMPLED_INTERVAL_HAS_UNRESOLVED_SURVIVORS",
        "scope": config["scope"],
        "candidate_count": count,
        "t_start": str(t_start), "t_end_inclusive": str(t_end),
        "n_min": str(n_min), "n_max": str(n_max),
        "fixed_class_rejections": sum(r["new_rejections"] for r in fixed_rules),
        "congruence_rejections_including_fixed": sieve_rejections,
        "sieve_survivors": len(survivors), "explicit_divisor_rejections": len(exact),
        "unresolved_survivors": len(remaining),
        "all_eight_probable_prime_uncertified": sum(
            r["status"] == "ALL_EIGHT_PROBABLE_PRIME_UNCERTIFIED" for r in remaining),
        "sieve_rule_count": rule_count,
        "stages": stages,
        "formal_lean_verified": False, "full_root_proved": False,
        "independently_replayed": False,
        "probable_primality_never_used_as_a_rejection_certificate": True,
    }
    receipt = {
        **binding,
        "chunk_index": chunk_index,
        "started_at": started_at, "completed_at": utc_now(),
        "elapsed_seconds": time.monotonic() - started,
        "exit_code": 0,
        "python_version": platform.python_version(), "numpy_version": np.__version__,
        "sympy_version": sympy.__version__,
        "factor_version": config["observed_factor_version"],
        "factor_timeout_seconds": core.FACTOR_TIMEOUT_SECONDS,
        "factor_workers": core.FACTOR_WORKERS,
        "scope": config["scope"], "formal_lean_verified": False,
    }
    members = {
        "request.json": json_bytes(request),
        "fixed_rules.json": json_bytes(fixed_rules),
        "stages.json": json_bytes(stages),
        "sieve_rules.jsonl": rule_lines.getvalue(),
        "sieve_survivors.json": json_bytes(survivors),
        "candidate_records.jsonl": "".join(
            json.dumps(r, separators=(",", ":")) + "\n" for r in candidate_records).encode(),
        "remaining_candidates.json": json_bytes(remaining),
        "summary.json": json_bytes(summary),
        "receipt.json": json_bytes(receipt),
    }
    archive_bytes = make_archive(members)
    index_record = {
        key: value for key, value in summary.items() if key != "stages"
    }
    index_record.update(
        summary_sha256=sha(members["summary.json"]),
        receipt_sha256=sha(members["receipt.json"]),
        archive_sha256=sha(archive_bytes), archive_bytes=len(archive_bytes),
        elapsed_seconds=receipt["elapsed_seconds"],
    )
    return archive_bytes, index_record


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    source = Path(__file__).resolve()
    helper = Path(core.__file__).resolve()
    config_bytes = args.config.read_bytes()
    config = json.loads(config_bytes)
    binding = {
        "runner_source_sha256": sha(source.read_bytes()),
        "helper_source_sha256": sha(helper.read_bytes()),
        "config_sha256": sha(config_bytes),
    }
    if binding["runner_source_sha256"] != config["required_runner_sha256"]:
        raise RuntimeError("Runner source does not match the approved configuration")
    if binding["helper_source_sha256"] != config["required_helper_sha256"]:
        raise RuntimeError("Arithmetic helper source does not match the configuration")
    if config["W"] != core.W or config["stop_on_unresolved"] is not True:
        raise ValueError("Wheel or stop rule mismatch")
    if not 0 < config["chunk_size"] <= 1 << 24 or config["chunk_count"] < 1:
        raise ValueError("Invalid bounded chunk configuration")
    shifts = tuple(config["sieve_shifts"])
    if len(set(shifts)) != len(shifts) or not shifts:
        raise ValueError("Sieve shifts must be distinct and nonempty")
    if any(type(k) is not int or k < 1 or core.W % k != 0 for k in shifts):
        raise ValueError("Every sieve shift must be a positive divisor of W")
    if any(4 * len(core.divisors_small(k)) <= k + 2 for k in shifts):
        raise ValueError("Every sieve shift must supply a strict paired-divisor violation")
    if not set(core.FORM_TEST_ORDER).issubset(shifts):
        raise ValueError("The original eight cofactor shifts must be included")
    if config["first_chunk_index"] < 0:
        raise ValueError("Chunk numbering must be nonnegative")
    if config["prime_bound"] < 17:
        raise ValueError("Prime bound must include a modulus coprime to the wheel")
    t_start = int(config["t_start"])
    if t_start != int(config["previous_run_t_end_inclusive"]) + 1:
        raise ValueError("Continuation must start exactly one beyond the preceding endpoint")
    final_t = t_start + config["chunk_count"] * config["chunk_size"] - 1
    if final_t != int(config["expected_final_t_end_inclusive"]) or \
            core.W * final_t != int(config["expected_final_n"]):
        raise ValueError("Configured final boundary disagrees with the computed range")
    if t_start <= 0:
        raise ValueError("Only positive multiplier intervals are supported")
    output = args.output_dir.resolve()
    if output.exists() and any(output.iterdir()):
        raise SystemExit("Refusing to overwrite a nonempty run directory")
    output.mkdir(parents=True, exist_ok=True)
    (output / "run_config.json").write_bytes(config_bytes)
    factor_binary = shutil.which("factor")
    if factor_binary is None:
        raise RuntimeError("GNU factor is required")
    factor_version = subprocess.run([factor_binary, "--version"], capture_output=True,
                                    text=True, timeout=2).stdout.splitlines()[0]
    # This environment observation is recorded in each receipt; input bytes
    # remain frozen and retain their own independently computed hash.
    config["observed_factor_version"] = factor_version
    primes = [p for p in core.primes_through(config["prime_bound"])
              if math.gcd(p, core.W) == 1]
    inverses = {p: pow(core.W, -1, p) for p in primes}
    if any(core.W * inverses[p] % p != 1 for p in primes):
        raise ArithmeticError("Bad modular inverse")
    started = time.monotonic()
    started_at = utc_now()
    records = []
    status = "RUNNING"
    with (output / "chunk_index.jsonl").open("w") as index_stream:
        for chunk_offset in range(config["chunk_count"]):
            chunk_index = config["first_chunk_index"] + chunk_offset
            chunk_start = t_start + chunk_offset * config["chunk_size"]
            archive_bytes, record = run_chunk(
                chunk_index, chunk_start, config, binding, primes, inverses, factor_binary)
            if binding["runner_source_sha256"] != sha(source.read_bytes()) or \
                    binding["helper_source_sha256"] != sha(helper.read_bytes()):
                raise RuntimeError("A source changed during execution")
            if binding["config_sha256"] != sha(args.config.read_bytes()):
                raise RuntimeError("The input configuration changed during execution")
            existing_bytes = sum(p.stat().st_size for p in output.iterdir() if p.is_file())
            if existing_bytes + len(archive_bytes) + 65536 > config["max_output_bytes"]:
                status = "STORAGE_LIMIT_BEFORE_ARCHIVE_WRITE"
                print(json.dumps({"stage": status, "chunk_index": chunk_index}), flush=True)
                break
            archive_name = f"chunk_{chunk_index:03d}.tar.gz"
            temporary = output / (archive_name + ".partial")
            temporary.write_bytes(archive_bytes)
            temporary.replace(output / archive_name)
            record["archive"] = archive_name
            records.append(record)
            index_stream.write(json.dumps(record, separators=(",", ":")) + "\n")
            index_stream.flush()
            progress = {
                **binding, "status": "RUNNING", "completed_chunks": len(records),
                "requested_chunks": config["chunk_count"],
                "completed_candidate_count": sum(r["candidate_count"] for r in records),
                "t_start": str(t_start), "t_end_inclusive": record["t_end_inclusive"],
                "explicit_divisor_rejections": sum(r["explicit_divisor_rejections"] for r in records),
                "unresolved_survivors": sum(r["unresolved_survivors"] for r in records),
            }
            atomic_json(output / "progress.json", progress)
            print(json.dumps({
                "stage": "chunk_complete", "chunk_index": chunk_index,
                "t_start": record["t_start"], "t_end_inclusive": record["t_end_inclusive"],
                "sieve_survivors": record["sieve_survivors"],
                "explicit_divisor_rejections": record["explicit_divisor_rejections"],
                "unresolved_survivors": record["unresolved_survivors"],
                "archive_bytes": len(archive_bytes),
                "elapsed_seconds": record["elapsed_seconds"],
            }), flush=True)
            if record["unresolved_survivors"]:
                status = "STOPPED_ON_UNRESOLVED_CANDIDATE"
                break
        else:
            status = "ALL_REQUESTED_CHUNKS_EXACTLY_REJECTED"
    summary = {
        **binding, "status": status, "scope": config["scope"],
        "requested_chunks": config["chunk_count"], "completed_chunks": len(records),
        "requested_candidate_count": config["chunk_count"] * config["chunk_size"],
        "completed_candidate_count": sum(r["candidate_count"] for r in records),
        "t_start": str(t_start),
        "t_end_inclusive": records[-1]["t_end_inclusive"] if records else None,
        "congruence_rejections_including_fixed": sum(r["congruence_rejections_including_fixed"] for r in records),
        "explicit_divisor_rejections": sum(r["explicit_divisor_rejections"] for r in records),
        "unresolved_survivors": sum(r["unresolved_survivors"] for r in records),
        "all_eight_probable_prime_uncertified": sum(r["all_eight_probable_prime_uncertified"] for r in records),
        "archive_bytes": sum(r["archive_bytes"] for r in records),
        "full_root_proved": False, "formal_lean_verified": False,
        "independently_replayed": False,
    }
    atomic_json(output / "run_summary.json", summary)
    atomic_json(output / "progress.json", summary)
    receipt = {
        **binding, "started_at": started_at, "completed_at": utc_now(),
        "elapsed_seconds": time.monotonic() - started, "exit_code": 0,
        "argv": [sys.executable, str(source), "--config", str(args.config.resolve()),
                 "--output-dir", str(output)],
        "sources_and_config_unchanged_after_each_chunk": True,
        "status": status, "formal_lean_verified": False,
    }
    atomic_json(output / "run_receipt.json", receipt)
    manifest = [f"{sha(p.read_bytes())}  {p.name}" for p in sorted(output.iterdir())
                if p.is_file() and p.name != "SHA256SUMS"]
    (output / "SHA256SUMS").write_text("\n".join(manifest) + "\n")
    print(json.dumps({"stage": "run_complete", **summary,
                      "elapsed_seconds": receipt["elapsed_seconds"]}), flush=True)


if __name__ == "__main__":
    main()
