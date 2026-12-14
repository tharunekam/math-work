#!/usr/bin/env python3
"""Bounded, resumable diagnostic trace for the frozen original H3 packet 716.

This produces candidate checkpoints only. Acceptance requires subsequent Lean
proofs of the entire original frontier/advance equalities. It does not run a
second full-row search or invoke native_decide.
"""

from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import time

SESSION = "sess-20261214-0600-9a73"
CLAIM = "fccf06660470d3197e30459dc3e368debaf160ca"
ORIGINAL_SOURCE_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
MANIFEST_PATH = "lemmas/E1052H3Ced9/remaining/manifest.json"
MANIFEST_SHA256 = "bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04"
SOURCE_SHA256 = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
HEADER_PATH = "lemmas/E1052H3Ced9/remaining/CellOrdinary20149.lean"
HEADER_SHA256 = "e899562b6c7ad7fa0346a9012799404e2b9308a8fd00a7366c6427080de119bf"
PACKET_INDEX = 716
CHUNK_ACTIONS = 32
MAX_BYTES = 32 * 1024 * 1024
MEMORY_MIB = 2200
COMMAND_SECONDS = 300
EXPERIMENT_SECONDS = 2700

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def utc() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def read_git(repo: Path, path: str) -> bytes:
    # Inputs are exact bytes fetched from the immutable source commit.
    # No git operation or mutation is performed by this diagnostic driver.
    return (Path(__file__).resolve().parent.parent / "inputs" / Path(path).name).read_bytes()


def require_hash(data: bytes, expected: str, description: str) -> None:
    actual = sha(data)
    if actual != expected:
        raise RuntimeError(f"{description} hash mismatch: {actual} != {expected}")


def expand_packed(cell: int) -> tuple[int, int]:
    """Untrusted cross-check of the original variable-width digit encoding."""
    word = cell >> 7
    digits: list[int] = []
    while word:
        if word & 1:
            digits.append(8)
            word >>= 1
        else:
            digits.append(1 if word & 2 else 0)
            word >>= 2
    code = 0
    for digit in reversed(digits):
        code = digit + 9 * code
    return code, len(digits)


def read_checkpoints(path: Path) -> list[dict]:
    if path.stat().st_size > MAX_BYTES:
        raise RuntimeError("resume trace exceeds the output limit")
    rows = []
    lines = path.read_text().splitlines()
    for i, line in enumerate(lines):
        try:
            value = json.loads(line)
        except json.JSONDecodeError:
            if i == len(lines) - 1:
                break  # a killed producer may leave one incomplete final line
            raise
        if value.get("kind") == "checkpoint":
            if not value.get("diagnostic_rebuild_equal"):
                raise RuntimeError("trace reports unequal reconstructed frontier")
            if not value.get("diagnostic_code_quotient_equal"):
                raise RuntimeError("trace reports unequal code quotient")
            rows.append(value)
    return rows


def lean_path(path: list[list[int]] | None) -> str:
    if path is None:
        return "none"
    if len(path) > 55:
        raise RuntimeError("resume path exceeds the original root depth")
    pairs = []
    for pair in path:
        if len(pair) != 2 or any(type(x) is not int or x < 0 for x in pair):
            raise RuntimeError("malformed nonnegative opcode/child-index pair")
        opcode, child = pair
        if opcode > 8:
            raise RuntimeError("original action opcode is outside base nine")
        pairs.append(f"({opcode}, {child})")
    return "some [" + ", ".join(pairs) + "]"


def owned_bytes(root: Path) -> int:
    return sum(p.stat().st_size for p in root.rglob("*") if p.is_file())


def run_bounded(command: list[str], *, cwd: Path, env: dict[str, str],
                work: Path, name: str, deadline: float) -> dict:
    original_name = name
    attempt = 1
    while (work / f"{name}.receipt.json").exists():
        attempt += 1
        name = f"{original_name}-attempt{attempt:02d}"
    stdout_path = work / f"{name}.stdout.jsonl"
    stderr_path = work / f"{name}.stderr.txt"
    begin = time.monotonic()
    wall_budget = min(COMMAND_SECONDS, max(0, deadline - time.time()))
    if wall_budget <= 0:
        raise RuntimeError("2700-second experiment budget exhausted")

    def limits() -> None:
        # Lean reserves virtual address space that is not resident memory.
        # RLIMIT_AS is therefore not the inherited RSS policy and prevents
        # startup. Actual peak RSS from wait4 is a mandatory post-run gate.
        resource.setrlimit(resource.RLIMIT_CPU, (COMMAND_SECONDS, COMMAND_SECONDS + 1))
        resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_BYTES, MAX_BYTES))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    reason = None
    usage = None
    status = None
    with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
        child = subprocess.Popen(command, cwd=cwd, env=env, stdout=out, stderr=err,
                                 start_new_session=True, preexec_fn=limits)
        while True:
            pid, waited_status, waited_usage = os.wait4(child.pid, os.WNOHANG)
            if pid:
                status, usage = waited_status, waited_usage
                break
            if time.monotonic() - begin > wall_budget:
                reason = "command_wall_timeout"
            elif owned_bytes(work) > MAX_BYTES:
                reason = "owned_output_bytes_limit"
            if reason:
                os.killpg(child.pid, signal.SIGTERM)
                termination_time = time.monotonic()
                while True:
                    pid, waited_status, waited_usage = os.wait4(child.pid, os.WNOHANG)
                    if pid:
                        status, usage = waited_status, waited_usage
                        break
                    if time.monotonic() - termination_time > 2:
                        os.killpg(child.pid, signal.SIGKILL)
                        _, status, usage = os.wait4(child.pid, 0)
                        break
                    time.sleep(0.05)
                break
            time.sleep(0.05)
        child.returncode = os.waitstatus_to_exitcode(status)
    rss_gate = usage.ru_maxrss <= MEMORY_MIB * 1024
    if not rss_gate and reason is None:
        reason = "measured_peak_rss_exceeds_policy"
    receipt = {
        "session_id": SESSION,
        "proof_status": "untrusted_diagnostic_only",
        "command": command,
        "cwd": str(cwd),
        "lean_path": env["LEAN_PATH"],
        "exit_code": child.returncode,
        "elapsed_seconds": time.monotonic() - begin,
        "peak_rss_kib": usage.ru_maxrss,
        "peak_rss_measurement": "POSIX wait4 child rusage on Linux, not /proc sampling",
        "user_cpu_seconds": usage.ru_utime,
        "system_cpu_seconds": usage.ru_stime,
        "stop_reason": reason,
        "resource_gate_passed": reason is None,
        "limits": {"threads": 1, "heap_mib": MEMORY_MIB,
                   "rss_acceptance_limit_mib": MEMORY_MIB,
                   "rss_enforcement": "mandatory post-run wait4 peak gate; no address-space cap",
                   "command_seconds": COMMAND_SECONDS, "experiment_seconds": EXPERIMENT_SECONDS,
                   "owned_output_bytes": MAX_BYTES},
        "stdout": {"path": str(stdout_path), "sha256": sha(stdout_path.read_bytes()),
                   "bytes": stdout_path.stat().st_size},
        "stderr": {"path": str(stderr_path), "sha256": sha(stderr_path.read_bytes()),
                   "bytes": stderr_path.stat().st_size},
        "finished_utc": utc(),
    }
    write_json(work / f"{name}.receipt.json", receipt)
    print(json.dumps({"phase": name, "exit_code": child.returncode,
                      "elapsed_seconds": receipt["elapsed_seconds"],
                      "peak_rss_kib": usage.ru_maxrss, "stop_reason": reason}), flush=True)
    return receipt


def consolidate(work: Path, source_size: int) -> None:
    by_actions = {}
    for path in sorted(work.glob("trace-*.stdout.jsonl")):
        for row in read_checkpoints(path):
            actions = row["consumed_actions"]
            compact = {"actions": actions, "path": row["frontier_path"],
                       "pending_count": row["pending_count"]}
            if actions in by_actions and by_actions[actions] != compact:
                raise RuntimeError(f"conflicting diagnostic checkpoints at action {actions}")
            by_actions[actions] = compact
    checkpoints = [by_actions[n] for n in sorted(by_actions)]
    write_json(work / "compact-paths.json", {
        "session_id": SESSION, "proof_status": "untrusted_diagnostic_only",
        "packet_index": PACKET_INDEX, "checkpoints": checkpoints,
    })
    data = "import lemmas.E1052Session9a73.Frontier\n\n"
    data += "/-- Untrusted candidate data. No row or segment theorem is asserted. -/\n"
    data += "def row716CompactCandidates : List (Nat × Option E1052Session9a73.Path) := [\n"
    data += ",\n".join(f"  ({r['actions']}, {lean_path(r['path'])})" for r in checkpoints)
    data += "\n]\n"
    (work / "CompactCandidates.lean").write_text(data)
    write_json(work / "compact-size.json", {
        "proof_status": "untrusted_diagnostic_only", "checkpoints": len(checkpoints),
        "candidate_source_bytes": len(data.encode()),
        "original_numeric_source_bytes": source_size,
        "sum_excludes_adapters_and_proofs": source_size + len(data.encode()),
        "last_actions": checkpoints[-1]["actions"] if checkpoints else None,
        "terminal_frontier": bool(checkpoints and checkpoints[-1]["path"] is None),
        "maximum_pending_count": max((r["pending_count"] for r in checkpoints), default=0),
    })


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[5])
    parser.add_argument("--work", type=Path, default=Path("row716-generator"))
    parser.add_argument("--numeric-source", type=Path)
    parser.add_argument("--manifest", type=Path, required=True, help="Exact immutable manifest bytes; no duplicate retained copy is required")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--max-segments", type=int, default=0,
                        help="0 means enough 32-action segments for the remaining packed digits")
    parser.add_argument("--resume", type=Path)
    args = parser.parse_args()
    repo, work = args.repo.resolve(), args.work.resolve()
    source = (args.numeric_source or repo.parent / "e1052-build/PureNumericDefault.lean").resolve()
    generator = Path(__file__).resolve().with_name("CompactTrace9a73.lean")
    lean = shutil.which(args.lean)
    if lean is None:
        raise RuntimeError("source lean-runtime/env.sh before invoking this script")
    work.mkdir(parents=True, exist_ok=True)
    experiment = work / "experiment.json"
    if experiment.exists():
        policy = json.loads(experiment.read_text())
        if policy["session_id"] != SESSION:
            raise RuntimeError("existing work directory belongs to a different session")
    else:
        policy = {"session_id": SESSION, "started_utc": utc(), "started_epoch": time.time(),
                  "claim_commit": CLAIM, "proof_status": "untrusted_diagnostic_only"}
        policy["deadline_epoch"] = policy["started_epoch"] + EXPERIMENT_SECONDS
        write_json(experiment, policy)
    deadline = policy["deadline_epoch"]

    manifest_bytes = args.manifest.resolve().read_bytes()
    header_bytes = read_git(repo, HEADER_PATH)
    source_bytes = source.read_bytes()
    require_hash(manifest_bytes, MANIFEST_SHA256, "immutable row manifest")
    require_hash(header_bytes, HEADER_SHA256, "immutable row header")
    require_hash(source_bytes, SOURCE_SHA256, "original numeric source")
    manifest = json.loads(manifest_bytes)
    row = manifest["rows"][PACKET_INDEX]
    if (row["mode"], row["base"], row["original_index"], row["module"]) != (
        "ordinary", 20149, 654, "CellOrdinary20149"
    ):
        raise RuntimeError("packet716 identity differs from the claimed original row")
    certificate = row["certificate"]
    if header_bytes.decode().count(certificate) != 2:
        raise RuntimeError("position and accepted header must contain the exact same certificate")
    cell = int(certificate, 16)
    initial_code, encoded_actions = expand_packed(cell)
    binding = {
        "session_id": SESSION, "claim_commit": CLAIM, "read_commit": ORIGINAL_SOURCE_COMMIT,
        "historical_original_source_commit": ORIGINAL_SOURCE_COMMIT,
        "manifest_path": MANIFEST_PATH, "manifest_sha256": sha(manifest_bytes),
        "manifest_local_read_path": str(args.manifest.resolve()),
        "header_path": HEADER_PATH, "header_sha256": sha(header_bytes),
        "numeric_source": str(source), "numeric_source_sha256": sha(source_bytes),
        "generator_sha256": sha(generator.read_bytes()),
        "driver_sha256": sha(Path(__file__).read_bytes()),
        "packet_index": PACKET_INDEX, "row": row,
        "packed_bit_length": cell.bit_length(), "cut_exponent": cell % 128,
        "encoded_actions_diagnostic": encoded_actions,
        "expanded_code_sha256_decimal": sha(str(initial_code).encode()),
        "proof_status": "untrusted_diagnostic_only",
        "header_git_blob": "38cd79eabcbaca5065796b1259e1cdc1f8d36d65",
        "certificate_ascii_bytes": len(certificate.encode()),
        "certificate_sha256": sha(certificate.encode()),
    }
    write_json(work / "input-binding.json", binding)
    print(json.dumps({"packet_index": PACKET_INDEX, "mode": row["mode"], "base": row["base"],
                      "encoded_actions_diagnostic": encoded_actions,
                      "packed_bit_length": cell.bit_length(), "cut_exponent": cell % 128}), flush=True)

    start_actions, start_path, start_code = 0, [], None
    if args.resume:
        rows = read_checkpoints(args.resume.resolve())
        if not rows:
            raise RuntimeError("resume file contains no complete usable checkpoint")
        checkpoint = rows[-1]
        start_actions = checkpoint["consumed_actions"]
        start_path = checkpoint["frontier_path"]
        start_code = int(checkpoint["code_decimal"])
        if start_code != initial_code // 9 ** start_actions:
            raise RuntimeError("resume code is not the original packet's exact suffix")
    max_segments = args.max_segments or math.ceil(max(0, encoded_actions - start_actions) / CHUNK_ACTIONS) + 1
    if max_segments < 1:
        raise RuntimeError("at least one segment slot is required")
    env = os.environ.copy()
    env["LEAN_PATH"] = ":".join([str(work), str(source.parent), str(repo)])
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_IMPORT_WORKERS"] = "1"
    module = work / "CompactTrace9a73.olean"
    compile_binding = work / "compiled-generator-sha256.txt"
    current_generator_hash = sha(generator.read_bytes())
    if not (module.exists() and compile_binding.exists()
            and compile_binding.read_text().strip() == current_generator_hash):
        result = run_bounded(
            [lean, "-j1", f"-M{MEMORY_MIB}", "-o", str(module), generator.name],
            cwd=generator.parent, env=env, work=work, name="compile-generator", deadline=deadline,
        )
        if result["exit_code"] != 0 or not result["resource_gate_passed"]:
            raise SystemExit(result["exit_code"] or 1)
        compile_binding.write_text(current_generator_hash + "\n")
    main_source = "import CompactTrace9a73\n\n"
    main_source += "def main : IO Unit :=\n"
    main_source += f"  E1052Row716CompactTrace9a73.run {certificate} {CHUNK_ACTIONS} {max_segments} {start_actions}\n"
    main_source += f"    ({lean_path(start_path)}) "
    main_source += "none\n" if start_code is None else f"(some {start_code})\n"
    entry = work / f"TraceFrom{start_actions}.lean"
    entry.write_text(main_source)
    result = run_bounded(
        [lean, "-j1", f"-M{MEMORY_MIB}", "--run", str(entry)],
        cwd=work, env=env, work=work, name=f"trace-{start_actions:05d}", deadline=deadline,
    )
    consolidate(work, len(source_bytes))
    print((work / "compact-size.json").read_text(), flush=True)
    if result["exit_code"] != 0 or not result["resource_gate_passed"]:
        raise SystemExit(result["exit_code"] or 1)


if __name__ == "__main__":
    main()
