#!/usr/bin/env python3
"""Bind one exact A292570 H1 candidate to an unmodified official checker run.

Usage: python run_official_check.py EXPECTED_SHA256
Run only after the assembled source is reviewed and copied into checker/proofs.
This wrapper records evidence; it changes no official checker limit or trust rule.
"""
from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
RUNTIME = ROOT / "active-work/runtime"
PACKET = ROOT / "active-work/a292570"
CHECKER = RUNTIME / "checker"
RELATIVE = "proofs/oeis-a292570.R1.H1.lean"
SOURCE = PACKET / RELATIVE
CHECKER_SOURCE = CHECKER / RELATIVE
EXPECTED_STATEMENT = "e1837d2a2bb534af8a806c5914de81e70b91823f"
EXPECTED_REDUCTION = "5d225c5b30b11e79ee6a1dfec9b54d2ed47b0177"

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def stamp():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def git_at(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True).strip()

def git(*args):
    return git_at(CHECKER, *args)

def main():
    if len(sys.argv) != 2 or not re.fullmatch(r"[0-9a-f]{64}", sys.argv[1]):
        raise SystemExit("Supply the reviewed exact proof SHA-256.")
    expected = sys.argv[1]
    assert digest(SOURCE) == expected == digest(CHECKER_SOURCE)
    assert SOURCE.read_bytes() == CHECKER_SOURCE.read_bytes()
    assert git("rev-parse", "HEAD:statements/oeis-a292570.lean") == EXPECTED_STATEMENT
    assert git("rev-parse", "HEAD:reductions/oeis-a292570.R1.lean") == EXPECTED_REDUCTION
    trusted = {}
    for rel in ["tools/check.sh", "tools/lint.py", "tools/oma_stage.lean",
                "tools/proof_checkout.py", "tools/oma_audit.lean"]:
        blob = git("rev-parse", "HEAD:" + rel)
        actual = git("hash-object", str(CHECKER / rel))
        assert actual == blob, "Modified trusted checker input: " + rel
        trusted[rel] = {"git_blob": blob, "sha256": digest(CHECKER / rel)}
    fc = git_at(RUNTIME / "formal", "rev-parse", "HEAD")
    mathlib = git_at(RUNTIME / "formal/.lake/packages/mathlib", "rev-parse", "HEAD")
    assert fc == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert mathlib == "0df444a360eaa60ab8c11dca51a86af692955474"
    run_id = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    out = PACKET / "receipts" / run_id
    out.mkdir(parents=True, exist_ok=False)
    verdict = RUNTIME / ("verdict-a292570-h1-" + run_id + ".json")
    assert not verdict.exists()
    command = [str(RUNTIME / "run"), "check", RELATIVE, str(verdict)]
    receipt = {
        "started_utc": stamp(), "state": "queued_or_running", "command": command,
        "target": "OMA.R_oeis_a292570_R1.H1", "theorem": "OMA.solution",
        "source_sha256": expected, "source_bytes": SOURCE.stat().st_size,
        "source_git_blob": git("hash-object", str(CHECKER_SOURCE)),
        "checker_revision": git("rev-parse", "HEAD"), "trusted_checker_inputs": trusted,
        "statement_git_blob": EXPECTED_STATEMENT, "prerequisite_git_blob": EXPECTED_REDUCTION,
        "formal_conjectures_revision": fc, "mathlib_revision": mathlib,
        "lean_toolchain": (RUNTIME / "formal/lean-toolchain").read_text().strip(),
        "canonical_runtime_lock": "/workspace/scratch/993f2fea07fd/lean-env/runtime.lock",
        "exclusive_lock_wait_seconds": 1800,
        "private_runner_sha256": digest(RUNTIME / "run"),
        "pinned_lock_adapter_sha256": digest(RUNTIME / "runtime_lock.sh"),
        "official_checker_modified": False,
        "scope": "Finite registered H1 only; not H2 or the unbounded root."
    }
    receipt_path = out / "checker-receipt.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"run_id": run_id, "receipt": str(receipt_path), "state": "queued_or_running"}), flush=True)
    started = time.monotonic()
    with (out / "stdout.txt").open("wb") as stdout, (out / "stderr.txt").open("wb") as stderr:
        result = subprocess.run(command, cwd=ROOT, stdout=stdout, stderr=stderr)
    receipt.update(finished_utc=stamp(), wall_seconds=round(time.monotonic()-started,3),
                   exit_code=result.returncode, state="finished",
                   source_sha256_after=digest(SOURCE), checker_source_sha256_after=digest(CHECKER_SOURCE))
    receipt["trusted_checker_inputs_after"] = {
        rel: {"git_blob":git("hash-object", str(CHECKER / rel)), "sha256":digest(CHECKER / rel)}
        for rel in trusted
    }
    if verdict.exists():
        data = verdict.read_bytes()
        (out / "verdict.json").write_bytes(data)
        receipt["verdict_sha256"] = hashlib.sha256(data).hexdigest()
        try:
            receipt["official_verdict"] = json.loads(data)
        except json.JSONDecodeError:
            receipt["official_verdict"] = None
            receipt["official_verdict_error"] = "Checker output was not valid JSON."
    else:
        receipt["official_verdict"] = None
        receipt["absence_note"] = "No verdict was produced; this is not acceptance."
    receipt["bindings_unchanged"] = (
        receipt["source_sha256_after"] == expected == receipt["checker_source_sha256_after"]
        and receipt["trusted_checker_inputs_after"] == trusted
    )
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt), flush=True)
    return result.returncode

if __name__ == "__main__":
    raise SystemExit(main())
