#!/usr/bin/env python3
"""Replay internal helpers against the pinned canonical question.

This script does not run or replace the upstream submission checker. Its success
certifies the listed auxiliary declarations and their exact type bridge only.
"""

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_head(path):
    return subprocess.check_output(
        ["git", "-C", str(path), "rev-parse", "HEAD"], text=True
    ).strip()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def invoke(argv, cwd, results, name, timeout):
    started = time.monotonic()
    stdout = results / (name + ".stdout.log")
    stderr = results / (name + ".stderr.log")
    with stdout.open("wb") as out, stderr.open("wb") as err:
        process = subprocess.Popen(
            argv, cwd=cwd, stdout=out, stderr=err, start_new_session=True
        )
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            code = 124
    receipt = {
        "argv": argv,
        "cwd": str(cwd),
        "exit_code": code,
        "elapsed_seconds": time.monotonic() - started,
        "stdout": stdout.read_text(errors="replace"),
        "stderr": stderr.read_text(errors="replace"),
    }
    write_json(results / (name + ".json"), receipt)
    require(code == 0, name + " failed with exit " + str(code))
    return receipt


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    evidence, formal, results = (
        args.evidence.resolve(), args.formal.resolve(), args.results.resolve()
    )
    results.mkdir(parents=True, exist_ok=True)
    request_path = Path(__file__).with_name("request.json")
    request = json.loads(request_path.read_text())
    record = {
        "recorded_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "scope": request["scope"],
        "full_root_proved": False,
        "official_checked": False,
        "internal_helpers_checked": False,
        "request_sha256": digest(request_path),
        "math_work_commit": git_head(evidence),
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
    }
    try:
        require(git_head(formal) == request["formal_commit"], "FC commit mismatch")
        require(
            (formal / "lean-toolchain").read_text().strip()
            == "leanprover/lean4:v" + request["lean_version"],
            "Lean toolchain file mismatch",
        )
        canonical = formal / "FormalConjectures/ErdosProblems/647.lean"
        require(
            digest(canonical) == request["canonical_source_sha256"],
            "Canonical question bytes mismatch",
        )
        source = evidence / request["source"]
        require(source.resolve().is_relative_to(evidence), "Source path escape")
        require(digest(source) == request["source_sha256"], "Helper bytes mismatch")
        record.update({
            "source": request["source"],
            "source_sha256": digest(source),
            "formal_commit": git_head(formal),
            "canonical_source_sha256": digest(canonical),
        })
        version = invoke(["lake", "env", "lean", "--version"], formal,
                         results, "lean-version", 300)["stdout"]
        require("version " + request["lean_version"] + "," in version,
                "Lean version mismatch")
        require(request["lean_commit"] in version, "Compiler commit mismatch")
        record["lean_version"] = version.strip()
        invoke(["lake", "exe", "cache", "get"], formal, results,
               "dependency-cache", 1800)
        manifest = json.loads((formal / "lake-manifest.json").read_text())
        packages = {}
        for package in manifest["packages"]:
            if package["type"] != "git":
                continue
            package_path = formal / ".lake/packages" / package["name"]
            actual = git_head(package_path)
            require(actual == package["rev"], "Package revision mismatch: " + package["name"])
            packages[package["name"]] = actual
        require(packages["mathlib"] == request["mathlib_commit"], "Mathlib pin mismatch")
        record["packages"] = packages
        invoke(["lake", "build", "FormalConjectures.ErdosProblems.«647»"],
               formal, results, "canonical-module-build", 1800)
        checked = invoke(
            ["lake", "env", "lean", "-j1", "-s65536",
             "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", str(source)],
            formal, results, "canonical-helper-check", 1800,
        )
        output = checked["stdout"] + checked["stderr"]
        require("sorryAx" not in output, "Forbidden sorryAx dependency")
        reports = {}
        pattern = r"'([^']+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
        for match in re.finditer(pattern, output, re.S):
            name = match.group(1)
            require(name not in reports, "Duplicate axiom report: " + name)
            axioms = {x.strip() for x in (match.group(3) or "").split(",") if x.strip()}
            require(axioms <= ALLOWED, "Forbidden axioms for " + name)
            reports[name] = sorted(axioms)
        require(set(reports) == set(request["expected_declarations"]),
                "Missing or unexpected declaration audit")
        require(digest(source) == request["source_sha256"], "Helper changed during check")
        require(digest(canonical) == request["canonical_source_sha256"],
                "Canonical question changed during check")
        record["declaration_axioms"] = reports
        record["internal_helpers_checked"] = True
        record["status"] = "VERIFIED_INTERNAL_HELPERS_AND_EXACT_TYPE_BRIDGE"
    except Exception as exc:
        record["status"] = "FAILED_OR_INCOMPLETE"
        record["error"] = str(exc)
        raise
    finally:
        write_json(results / "summary.json", record)
        rows = [
            digest(path) + "  " + path.relative_to(results).as_posix()
            for path in sorted(results.rglob("*"))
            if path.is_file() and path.name != "SHA256SUMS"
        ]
        (results / "SHA256SUMS").write_text("\n".join(rows) + "\n")
        print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
