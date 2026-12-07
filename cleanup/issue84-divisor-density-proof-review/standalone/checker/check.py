#!/usr/bin/env python3
"""Bind the standalone source and reuse the audited compiler-evidence parser."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

CHECKER = Path(__file__).resolve().parent
PACKET = CHECKER.parent
MODULAR_CHECKER = PACKET.parent / "checker"
BUNDLE = "A071324Median"
STATEMENT_SHA = "ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff"
BUNDLE_SHA = "02050124bc45d1a06b94464568abe96facb2320647d27cfb0a2cd306511644b2"
DECLARATIONS_SHA = "cbf17da1188fcf65bbedd84cdd534068f2f8dcb391aa61847471ab71cf2b1666"
SHARED_HASHES = {
    "stage.py": "8ffa1a0beb0e0c12849006bd2042de0b578feb2e382f30e03217d551e9bcabb3",
    "receipt.py": "a8b2065cb0855ca15c32b6f89a5acdace5a22fa0ea75f773ec48ebbaff574977",
}
GENERATION_SHA = "656eed427ceaca6cb1e2b61c0ae79cc11842c6955179f6a116433fb428e1e3cb"
TARGET = {"declaration": "A071324.median", "proposition": "A071324.MedianConjecture",
          "statement_sha256": STATEMENT_SHA}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def exact_file(path, digest):
    data = path.read_bytes()
    if sha(data) != digest:
        raise ValueError(f"Unexpected SHA-256 for {path.name}")
    return data


def shared_tool(name):
    path = MODULAR_CHECKER / name
    exact_file(path, SHARED_HASHES[name])
    return path


def validate_inputs(source, manifest_path):
    statement = exact_file(source / "A071324Statement.lean", STATEMENT_SHA)
    bundle = exact_file(source / f"{BUNDLE}.lean", BUNDLE_SHA)
    if not bundle.startswith(statement):
        raise ValueError("Standalone source lacks the exact original statement prefix")
    if re.findall(rb"^(?:public\s+)?import\s+([^\r\n]+)$", bundle, re.M) != [b"Mathlib"]:
        raise ValueError("Expected import Mathlib as the sole Lean import")
    exact_file(source / "generation.json", GENERATION_SHA)
    manifest = json.loads(manifest_path.read_bytes())
    if manifest["full_target"] != TARGET or manifest["modules"] != [
            {"name": BUNDLE, "sha256": BUNDLE_SHA}]:
        raise ValueError("Unexpected standalone module or target")
    names = manifest["declarations"]
    if len(names) != 41 or sha(("\n".join(names) + "\n").encode()) != DECLARATIONS_SHA:
        raise ValueError("Audit declarations differ from the verified 41-declaration list")
    return len(statement), len(bundle)


def stage(formal, results):
    manifest = CHECKER / "manifest.json"
    validate_inputs(PACKET, manifest)
    subprocess.run([sys.executable, "-I", shared_tool("stage.py"), PACKET,
                    manifest, formal, results], check=True)
    for name in ("A071324Statement.lean", "generation.json"):
        shutil.copyfile(PACKET / name, results / name)


def receipt(results):
    output = results / "research-receipt.json"
    output.unlink(missing_ok=True)
    report = {"success": False, "full_target_proved": False, "problems": []}
    try:
        prefix_length, bundle_length = validate_inputs(results, results / "manifest.json")
        run = subprocess.run([sys.executable, "-I", shared_tool("receipt.py"), results],
                             check=False)
        report = json.loads(output.read_bytes())
        if run.returncode != 0 or not report["success"]:
            report["problems"].append("Modular compiler-evidence parser rejected this run")
        if (report["kind"] != "unregistered_target_kernel_check"
                or report["full_target"] != TARGET
                or set(report["results"]) != {BUNDLE, "audit"}
                or set(report["axioms"]) != set(json.loads((results / "manifest.json").read_bytes())["declarations"])
                or not re.fullmatch(r"[0-9a-f]{40}", report["evidence_commit"])
                or any(report[k] for k in ("official_checker_run", "canonical_acceptance", "statement_registered"))):
            report["problems"].append("Standalone evidence scope or provenance mismatch")
        report["statement_prefix_bytes"] = prefix_length
        report["standalone_bytes"] = bundle_length
    except (OSError, ValueError, KeyError, TypeError) as exc:
        report["problems"].append(str(exc))
    report["kind"] = "unregistered_standalone_target_kernel_check"
    report["standalone_sha256"] = BUNDLE_SHA
    report["full_target"] = TARGET
    report["success"] = report["full_target_proved"] = not report["problems"]
    report["official_checker_run"] = report["canonical_acceptance"] = report["statement_registered"] = False
    output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"success": report["success"], "problems": report["problems"]}))
    return 0 if report["success"] else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    setup = commands.add_parser("stage")
    setup.add_argument("formal", type=Path)
    setup.add_argument("results", type=Path)
    audit = commands.add_parser("receipt")
    audit.add_argument("results", type=Path)
    args = parser.parse_args()
    if args.mode == "stage":
        stage(args.formal, args.results)
        return 0
    return receipt(args.results)


if __name__ == "__main__":
    raise SystemExit(main())
