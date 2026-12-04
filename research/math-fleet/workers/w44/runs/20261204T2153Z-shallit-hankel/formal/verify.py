"""Compile the local Shallit research helper and record its kernel dependencies."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


SOURCE_SHA256 = "79a03933130d1717e8024e420be47c6c0c0a74841898450225039651ed7a60fd"
THEOREMS = (
    "letter_zero", "letter_even", "letter_odd", "det_eq_zero_of_kernel", "refute_of_rows",
)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PREFIX = "[1, 2, 2, 3, 2, 3, 1, 4, 2, 3, 1, 4, 1, 2, 3, 2]"


def kernel_dependencies(log):
    used = {}
    for short_name in THEOREMS:
        name = "ShallitFourLetter." + short_name
        pattern = (
            r"^'" + re.escape(name) + r"' (?:does not depend on any axioms"
            r"|depends on axioms:\s*\[([^\]]*)\])\s*$"
        )
        matches = list(re.finditer(pattern, log, re.MULTILINE))
        if len(matches) != 1:
            raise ValueError("Expected one Lean dependency report for " + name)
        raw = matches[0].group(1) or ""
        axioms = {s.strip() for s in raw.split(",") if s.strip()}
        if axioms - ALLOWED_AXIOMS:
            raise ValueError(f"{name} has unexpected axioms {sorted(axioms - ALLOWED_AXIOMS)}")
        used[name] = sorted(axioms)
    if PREFIX not in [line.strip() for line in log.splitlines()]:
        raise ValueError("Prefix check differed from Shallit's sixteen printed terms")
    return used


def main():
    formal, results = map(Path, sys.argv[1:])
    source = Path(__file__).resolve().with_name("ShallitFourLetter.lean")
    actual = hashlib.sha256(source.read_bytes()).hexdigest()
    if actual != SOURCE_SHA256:
        raise ValueError("Source SHA-256 mismatch")
    command = ["lake", "env", "lean", str(source)]
    proc = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (results / "lean.log").write_bytes(proc.stdout)
    receipt = {
        "research_checkout": os.environ["GITHUB_SHA"],
        "actions_run": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "source_sha256": actual,
        "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
        "lean": "4.33.1",
        "command": command,
        "returncode": proc.returncode,
        "log_sha256": hashlib.sha256(proc.stdout).hexdigest(),
        "scope": "Standalone source elaboration, four-letter transitions and conditional null-vector criterion",
        "status": "FAIL",
    }
    try:
        proc.check_returncode()
        receipt["dependencies"] = kernel_dependencies(proc.stdout.decode("utf-8"))
        receipt["prefix_16"] = json.loads(PREFIX)
        receipt["status"] = "PASS"
    finally:
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")


if __name__ == "__main__":
    main()
