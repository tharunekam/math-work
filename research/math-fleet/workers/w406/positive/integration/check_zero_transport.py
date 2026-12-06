"""Compile the isolated Init transport and preserve every command and axiom report."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

THEOREMS = (
    "MathFleet.W406.ZeroTransport.nodeTest_agrees",
    "MathFleet.W406.ZeroTransport.successors_agree",
    "MathFleet.W406.ZeroTransport.valid_to_original",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main(native, results, lean):
    native, results = native.resolve(), results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((native / "zero-transport-source-manifest.json").read_text())
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("Unexpected Lean release")
    result = {
        "worker_commit": os.environ["GITHUB_SHA"],
        "run": os.environ["GITHUB_RUN_ID"],
        "attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "lean_version": version,
        "source_manifest": manifest,
        "scope": "Generic evaluator equality and original Valid induction transport in pure Init.",
        "commands": [],
        "axioms": {},
        "exit": 1,
    }
    for source in manifest["compile_order"]:
        path = native / source
        expected = next(row for row in manifest["sources"] if row["path"] == source)
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected["sha256"]:
            raise ValueError("Generated source hash changed before checking")
        command = [str(lean), "-j1", "-M", "1800", "-DwarningAsError=true",
                   "--root=" + str(native), "-o", str(path.with_suffix(".olean")), str(path)]
        start = time.monotonic()
        process = subprocess.run(command, env=dict(os.environ, LEAN_PATH=str(native)),
                                 capture_output=True, text=True)
        row = {
            "source": source, "source_sha256": expected["sha256"], "command": command,
            "exit": process.returncode, "seconds": round(time.monotonic() - start, 3),
            "stdout": process.stdout, "stderr": process.stderr,
        }
        result["commands"].append(row)
        (results / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
        print(json.dumps({"source": source, "exit": process.returncode,
                          "seconds": row["seconds"]}), flush=True)
        if process.returncode or process.stderr or re.search(r"\b(?:error|warning):", process.stdout):
            return result
    output = result["commands"][-1]["stdout"]
    for theorem in THEOREMS:
        clean = "'" + theorem + "' does not depend on any axioms"
        if clean in output:
            result["axioms"][theorem] = []
            continue
        found = re.search("'" + re.escape(theorem) + r"' depends on axioms:\s*\[([^\]]*)\]", output)
        if not found:
            raise ValueError("Missing transport axiom report " + theorem)
        axioms = [part.strip() for part in found.group(1).split(",") if part.strip()]
        if not set(axioms) <= ALLOWED:
            raise ValueError("Unsupported transport axiom " + theorem)
        result["axioms"][theorem] = axioms
    result["exit"] = 0
    (results / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("native", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("lean", type=Path)
    args = parser.parse_args()
    receipt = main(args.native, args.results, args.lean)
    raise SystemExit(receipt["exit"])
