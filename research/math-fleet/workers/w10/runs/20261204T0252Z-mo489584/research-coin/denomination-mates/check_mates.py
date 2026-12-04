"""Compile one immutable research source and bind the result to its bytes."""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

EXPECTED_SHA256 = "5190ffe5ef7bff937912835fbd29ee515faf5a5ea3a67d6abf8926e8f932b24c"
DECLARATIONS = [
    "OMA.CoinMates489584.progression_of_two_mates",
    "OMA.CoinMates489584.denomination_difference_unique",
    "OMA.CoinMates489584.partner_eq_of_double",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def utc_now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--lean", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    source = args.source.read_bytes()
    actual_hash = hashlib.sha256(source).hexdigest()
    if actual_hash != EXPECTED_SHA256:
        raise SystemExit("Exact source SHA-256 mismatch")
    shutil.copyfile(args.source, args.output / "DenominationMates.lean")
    version = subprocess.run(
        [args.lean, "--version"], cwd=args.formal,
        check=True, capture_output=True, text=True,
    ).stdout.strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise SystemExit("Unexpected Lean compiler")
    started = utc_now()
    command = [args.lean, str(args.source)]
    result = subprocess.run(
        command, cwd=args.formal, capture_output=True, timeout=900,
    )
    log = result.stdout + result.stderr
    (args.output / "kernel.log").write_bytes(log)
    decoded = log.decode("utf-8", errors="replace")
    reports = {}
    for name, content in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", decoded):
        reports[name] = [part.strip() for part in content.split(",") if part.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", decoded):
        reports[name] = []
    selected = {name: reports.get(name) for name in DECLARATIONS}
    axioms_allowed = all(
        names is not None and set(names) <= ALLOWED_AXIOMS
        for names in selected.values()
    )
    checked = result.returncode == 0 and axioms_allowed
    receipt = {
        "schema_version": 1,
        "kind": "standalone_research_lemma_check",
        "source": "DenominationMates.lean",
        "source_bytes": len(source),
        "source_sha256": actual_hash,
        "started_utc": started,
        "completed_utc": utc_now(),
        "command": command,
        "kernel_exit_code": result.returncode,
        "kernel_log": "kernel.log",
        "kernel_log_sha256": hashlib.sha256(log).hexdigest(),
        "axioms_by_theorem": selected,
        "axioms_allowed": axioms_allowed,
        "checked": checked,
        "official_checked": False,
        "root_solved": False,
        "runtime": {
            "lean": version,
            "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
        },
        "github": {
            "evidence_commit": os.environ.get("EVIDENCE_COMMIT"),
            "run_id": os.environ.get("GITHUB_RUN_ID"),
            "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        },
    }
    (args.output / "mates-check.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(decoded, end="" if decoded.endswith("\n") else "\n")
    print("W10_MATES_RECEIPT " + json.dumps(receipt, separators=(",", ":")))
    return 0 if checked else 1


if __name__ == "__main__":
    sys.exit(main())
