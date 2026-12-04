#!/usr/bin/env python3
"""Check a bounded generated example under explicit Lean process limits.

Run after sourcing the pinned Lean environment. Dependencies must be the exact
previously compiled primary ThmAChecker/Row6Checker files named below. This
driver records their hashes and the prior checker receipt, then compiles the
generic composition lemmas and each generated module into a separate directory.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time


PRIMARY_SOURCES = {
    "ThmAChecker": "ff97f7ea9a92ba51d85366f3857c9c5fd44d801cf22484566e0065ebeeceda43",
    "Row6Checker": "18b9fd815ab14bc43d6aab142a61623b76cc96b6945269055ab470dfa23ba855",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_one(source, module, build, environment):
    command = ["lean", "-j1", "-M2048", "-DwarningAsError=true", "-o",
               str(build / (module + ".olean")), str(source)]
    stdout_path, stderr_path = (build / (module + suffix) for suffix in (".stdout.txt", ".stderr.txt"))
    started = time.monotonic()
    pid = os.fork()
    if pid == 0:
        os.setsid()
        os.chdir(source.parent)
        with stdout_path.open("wb") as out, stderr_path.open("wb") as err:
            os.dup2(out.fileno(), 1)
            os.dup2(err.fileno(), 2)
            os.execvpe(command[0], command, environment)
        os._exit(127)
    timed_out = False
    while True:
        finished, status, usage = os.wait4(pid, os.WNOHANG)
        if finished:
            break
        if time.monotonic() - started > 50:
            timed_out = True
            os.killpg(pid, signal.SIGKILL)
            _, status, usage = os.wait4(pid, 0)
            break
        time.sleep(0.02)
    raw = source.read_bytes()
    stripped = re.sub(r"/\-.*?\-/", "", raw.decode(), flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    record = {
        "module": module, "command": command, "cwd": str(source.parent),
        "source_sha256": hashlib.sha256(raw).hexdigest(), "source_bytes": len(raw),
        "exit_status": os.waitstatus_to_exitcode(status), "timed_out": timed_out,
        "elapsed_seconds": round(time.monotonic() - started, 6),
        "peak_rss_kib": usage.ru_maxrss,
        "stdout": stdout_path.read_text(), "stderr": stderr_path.read_text(),
        "forbidden_tokens_outside_comments": re.findall(
            r"\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b", stripped),
    }
    olean = build / (module + ".olean")
    if record["exit_status"] == 0 and olean.exists():
        record["olean_sha256"] = sha(olean)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("generated", type=Path)
    parser.add_argument("--dependencies", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    options = parser.parse_args()
    root = Path(__file__).resolve().parent
    generated, dependencies, build = (p.resolve() for p in
                                     (options.generated, options.dependencies, options.build))
    manifest_path = generated / "generation.json"
    manifest = json.loads(manifest_path.read_text())
    if not 1 <= manifest["node_count"] <= 4096:
        raise ValueError("Only bounded generated inputs are allowed")
    if manifest["generator_sha256"] != sha(root / "generate_checks.py"):
        raise ValueError("Generator source differs from generation receipt")
    modules = manifest["modules"]
    if any(not re.fullmatch(r"Row6Generated(?:[0-9]{4}|Root)", name) for name in modules):
        raise ValueError("Unexpected generated module name")
    for name in modules:
        if sha(generated / (name + ".lean")) != manifest["module_hashes"][name]:
            raise ValueError("Generated source does not match its recorded hash")
    old_receipt_path = dependencies / "pilot.receipt.json"
    old_receipt = json.loads(old_receipt_path.read_text())
    if old_receipt["status"] != "PASS":
        raise ValueError("Dependencies do not have a passing original compile receipt")
    dependency_records = {}
    for name, expected in PRIMARY_SOURCES.items():
        source, olean = (dependencies / (name + suffix) for suffix in (".lean", ".olean"))
        if sha(source) != expected or old_receipt["source_files"][source.name]["sha256"] != expected:
            raise ValueError("Dependency source differs from the verified primary source")
        dependency_records[name] = {"source_sha256": expected, "olean_sha256": sha(olean)}
    build.mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ)
    environment["LEAN_PATH"] = str(build) + ":" + str(dependencies) + ":" + environment.get("LEAN_PATH", "")
    version = subprocess.check_output(["lean", "--version"], env=environment, text=True).strip()
    if "version 4.33.1" not in version:
        raise ValueError("This receipt must use the pinned Lean 4.33.1 toolchain")
    records = []
    for name, source in [("Row6ProofComposition", root / "Row6ProofComposition.lean")] + [
            (name, generated / (name + ".lean")) for name in modules]:
        row = compile_one(source, name, build, environment)
        records.append(row)
        print(json.dumps({key: row[key] for key in
                          ("module", "exit_status", "elapsed_seconds", "peak_rss_kib", "stdout", "stderr")}), flush=True)
        if row["exit_status"] or row["timed_out"] or row["forbidden_tokens_outside_comments"]:
            break
    output = "\n".join(row["stdout"] for row in records)
    axiom_free = re.findall(r"'([^']+)' does not depend on any axioms", output)
    dependencies_reported = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output, flags=re.S)
    expected_names = {"Row6.ProofComposition.advance_of_child", "Row6.ProofComposition.branch_of_children",
                      "Row6.Generated.root_check"} | {
                          f"Row6.Generated.node_{i:06d}_ok" for i in range(manifest["node_count"])}
    passed = (len(records) == len(modules) + 1 and all(row["exit_status"] == 0 and not row["timed_out"]
              and not row["forbidden_tokens_outside_comments"] for row in records)
              and not dependencies_reported and len(axiom_free) == len(expected_names)
              and set(axiom_free) == expected_names)
    receipt = {
        "status": "PASS" if passed else "FAIL", "completed_utc": datetime.now(timezone.utc).isoformat(),
        "lean_version": version, "resource_measurement": "os.wait4, Linux ru_maxrss in KiB",
        "resource_caps": {"lean_threads": 1, "lean_memory_limit_mib": 2048, "per_module_wall_timeout_seconds": 50},
        "generation_manifest_sha256": sha(manifest_path), "input_sha256": manifest["input_sha256"],
        "generator_sha256": sha(root / "generate_checks.py"), "driver_sha256": sha(Path(__file__)),
        "dependency_source_record": "https://zenodo.org/records/24734755",
        "dependency_prior_compile_receipt_sha256": sha(old_receipt_path),
        "dependencies": dependency_records, "commands": records,
        "axiom_free_declarations": axiom_free, "axiom_dependency_reports": dependencies_reported,
        "full_certificate_compiled": False, "e7_certificate_compiled": False,
        "checker_soundness_compiled_here": False, "mathematical_target_proved": False,
        "scope": "Generic checker composition and the supplied bounded state-indexed certificate only. Python transition validation is not trusted by Lean. The original checker guards and every child-state conversion are checked by the kernel.",
    }
    options.receipt.parent.mkdir(parents=True, exist_ok=True)
    options.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    raise SystemExit(0 if passed else 1)


if __name__ == "__main__":
    main()
