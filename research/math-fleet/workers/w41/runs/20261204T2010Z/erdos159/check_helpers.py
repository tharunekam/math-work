#!/usr/bin/env python3
"""Compile pinned research helpers and preserve their actual axiom audit.

This is not the official Left to Solve checker and cannot mark Erdős 159 solved.
Run within `lake env` in the pinned Formal Conjectures checkout.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--evidence", type=Path, required=True)
    args = parser.parse_args()
    packet, out, evidence = args.packet.resolve(), args.results.resolve(), args.evidence.resolve()
    out.mkdir(parents=True, exist_ok=True)
    request_bytes = (packet / "helper-check.json").read_bytes()
    spec = json.loads(request_bytes)
    (out / "helper-check.json").write_bytes(request_bytes)
    shutil.copyfile(Path(__file__).resolve(), out / "check_helpers.py")
    formal = Path.cwd().resolve()
    receipt = {
        "schema_version": 1, "scope": "Erdos159 counting and exchange research helpers",
        "full_problem_proved": False, "official_checker_run": False,
        "canonical_acceptance": False, "result": "incomplete",
        "request_sha256": digest(request_bytes), "commands": [], "sources": [],
        "github_sha": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "python_version": sys.version,
    }
    env = os.environ.copy()

    def invoke(argv, label, cwd=formal, timeout=900):
        started = time.monotonic()
        try:
            run = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, timeout=timeout)
            rc, stdout, stderr = run.returncode, run.stdout, run.stderr
        except subprocess.TimeoutExpired as exc:
            rc, stdout, stderr = 124, exc.stdout or b"", exc.stderr or b""
        (out / (label + ".stdout.log")).write_bytes(stdout)
        (out / (label + ".stderr.log")).write_bytes(stderr)
        receipt["commands"].append({
            "argv": argv, "cwd": str(cwd), "exit_code": rc,
            "seconds": round(time.monotonic() - started, 3),
            "stdout_sha256": digest(stdout), "stderr_sha256": digest(stderr),
            "stdout_file": label + ".stdout.log", "stderr_file": label + ".stderr.log",
        })
        if stdout:
            print(stdout.decode(errors="replace"), end="", flush=True)
        if stderr:
            print(stderr.decode(errors="replace"), end="", file=sys.stderr, flush=True)
        require(rc == 0, f"{label}: exit {rc}")
        return stdout.decode()

    try:
        head = invoke(["git", "rev-parse", "HEAD"], "evidence-head", evidence).strip()
        require(head == receipt["github_sha"], "evidence checkout is not the triggering commit")
        receipt["evidence_commit"] = head
        formal_head = invoke(["git", "rev-parse", "HEAD"], "formal-head").strip()
        require(formal_head == spec["formal_commit"], "wrong Formal Conjectures commit")
        receipt["formal_commit"] = formal_head
        manifest_bytes = (formal / "lake-manifest.json").read_bytes()
        require(digest(manifest_bytes) == spec["manifest_sha256"], "dependency lockfile differs")
        require((formal / "lean-toolchain").read_text().strip() == spec["lean_toolchain"], "wrong toolchain request")
        (out / "lake-manifest.json").write_bytes(manifest_bytes)
        receipt["packages"] = {}
        for package in json.loads(manifest_bytes)["packages"]:
            name, revision = package["name"], package["rev"]
            actual = invoke(["git", "rev-parse", "HEAD"], "package-" + name,
                            formal / ".lake/packages" / name).strip()
            require(actual == revision, "package revision differs: " + name)
            receipt["packages"][name] = actual
        require(receipt["packages"]["mathlib"] == spec["mathlib_commit"], "wrong Mathlib revision")
        version = invoke(["lean", "--version"], "lean-version")
        require("version 4.33.1" in version and spec["lean_compiler_commit"] in version,
                "unexpected Lean compiler identity")
        receipt["lean_version"] = version.strip()
        invoke(["lake", "build", "FormalConjectures.ErdosProblems.«159»"],
               "formal-problem-build", timeout=1200)
        work = Path(tempfile.mkdtemp(prefix="erdos159-helper-"))
        env["LEAN_PATH"] = str(work) + os.pathsep + env.get("LEAN_PATH", "")
        for source in spec["sources"]:
            name = source["file"]
            require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", name), "unsafe module filename")
            data = (packet / name).read_bytes()
            require(digest(data) == source["sha256"], "source hash differs: " + name)
            (work / name).write_bytes(data)
            (out / name).write_bytes(data)
            receipt["sources"].append({"file": name, "sha256": digest(data), "bytes": len(data)})
        declared_sources = {source["file"] for source in spec["sources"]}
        compile_modules = spec["compile_modules"]
        audit_modules = spec["audit_modules"]
        require(compile_modules and audit_modules, "module and audit lists must be nonempty")
        require(len(declared_sources) == len(spec["sources"]), "duplicate source filenames")
        require(len(compile_modules) == len(set(compile_modules)), "duplicate compiled module")
        require(len(audit_modules) == len(set(audit_modules)), "duplicate audit module")
        require(set(compile_modules).isdisjoint(audit_modules), "compile/audit lists overlap")
        require(set(compile_modules) | set(audit_modules) == declared_sources,
                "every declared source must be compiled or audited")
        compile_errors = []
        for name in compile_modules:
            module = work / name
            try:
                invoke(["lean", "--root=" + str(work), "-o", str(module.with_suffix(".olean")), str(module)],
                       "compile-" + module.stem, work)
            except ValueError as error:
                compile_errors.append(str(error))
        audits = []
        audit_errors = []
        for name in audit_modules:
            module = work / name
            try:
                audits.append(invoke(["lean", "--root=" + str(work), str(module)],
                                     "audit-" + module.stem, work))
            except ValueError as error:
                audit_errors.append(str(error))
        receipt["compile_errors"] = compile_errors
        receipt["audit_errors"] = audit_errors
        require(not compile_errors and not audit_errors,
                "; ".join(compile_errors + audit_errors))
        audit = "\n".join(audits)
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        receipt["declarations"] = {}
        for declaration in spec["declarations"]:
            pattern = re.escape("'" + declaration + "'")
            reports = re.findall(pattern + r" (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)", audit)
            require(len(reports) == 1, "missing or ambiguous axiom report: " + declaration)
            match = re.search(r"depends on axioms: \[([^\]]*)\]", reports[0])
            axioms = sorted(set(v.strip() for v in match[1].split(",") if v.strip())) if match else []
            require(set(axioms) <= allowed, "unapproved axiom in " + declaration)
            receipt["declarations"][declaration] = {"axioms": axioms}
        receipt["result"] = "helper_compile_signature_and_axiom_checks_passed"
    except Exception as error:
        receipt["error"] = str(error)
        receipt["result"] = "failed"
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    sums = [digest(path.read_bytes()) + "  " + path.relative_to(out).as_posix()
            for path in sorted(out.rglob("*")) if path.is_file() and path.name != "SHA256SUMS"]
    (out / "SHA256SUMS").write_text("\n".join(sums) + "\n")
    print(json.dumps({"result": receipt["result"], "full_problem_proved": False,
                      "receipt_sha256": digest((out / "receipt.json").read_bytes()),
                      "error": receipt.get("error")}))
    return 0 if receipt["result"] == "helper_compile_signature_and_axiom_checks_passed" else 1


if __name__ == "__main__":
    sys.exit(main())
