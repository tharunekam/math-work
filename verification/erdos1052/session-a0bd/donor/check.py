#!/usr/bin/env python3
"""Compile the exact owned donor helpers with the pinned Lean and audit imports."""

from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import time


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def messages(raw):
    parsed = []
    for line in raw.decode("utf-8", errors="replace").splitlines():
        try:
            item = json.loads(line)
        except ValueError:
            continue
        if isinstance(item, dict):
            parsed.append(item)
    return parsed


def main():
    evidence, formal, results = [Path(p).resolve() for p in sys.argv[1:]]
    results.mkdir(parents=True, exist_ok=True)
    request_path = evidence / "verification/erdos1052/session-a0bd/donor/request.json"
    raw_request = request_path.read_bytes()
    request = json.loads(raw_request)
    (results / "request.json").write_bytes(raw_request)
    observed = subprocess.check_output(["git", "-C", str(evidence), "rev-parse", "HEAD"], text=True).strip()
    assert observed == os.environ["GITHUB_SHA"]
    assert subprocess.check_output(["git", "-C", str(formal), "rev-parse", "HEAD"], text=True).strip() == request["formal_commit"]
    assert subprocess.check_output(["git", "-C", str(formal / ".lake/packages/mathlib"), "rev-parse", "HEAD"], text=True).strip() == request["mathlib_commit"]
    (results / "evidence-commit.txt").write_text(observed + "\n")
    commands = []
    source_records = []
    compiled_dir = formal / ".lake/build/lib/lean"
    compiled_dir.mkdir(parents=True, exist_ok=True)
    archived = results / "sources"
    archived.mkdir(exist_ok=True)

    def run(label, args, timeout=600):
        started = time.time()
        finished = subprocess.run(args, cwd=formal, capture_output=True, timeout=timeout)
        out = results / (label + ".stdout")
        err = results / (label + ".stderr")
        out.write_bytes(finished.stdout)
        err.write_bytes(finished.stderr)
        rec = {"label": label, "argv": args, "cwd": str(formal), "exit_code": finished.returncode,
               "elapsed_seconds": round(time.time() - started, 3),
               "stdout_sha256": digest(finished.stdout), "stderr_sha256": digest(finished.stderr)}
        commands.append(rec)
        (results / "commands.json").write_text(json.dumps(commands, indent=2) + "\n")
        print(json.dumps(rec), flush=True)
        if finished.returncode:
            print(finished.stdout.decode("utf-8", errors="replace"), flush=True)
            print(finished.stderr.decode("utf-8", errors="replace"), flush=True)
        assert finished.returncode == 0, label
        diagnostics = messages(finished.stdout) + messages(finished.stderr)
        assert not [m for m in diagnostics if m.get("severity") in {"error", "warning"}], label
        return diagnostics

    for entry in request["modules"]:
        src = evidence / entry["path"]
        raw = src.read_bytes()
        assert digest(raw) == entry["sha256"], entry["path"]
        git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert git_blob == entry["git_blob"], entry["path"]
        module = entry["module"]
        assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module)
        (formal / (module + ".lean")).write_bytes(raw)
        (archived / (module + ".lean")).write_bytes(raw)
        obj = compiled_dir / (module + ".olean")
        run(module, ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--json", "-o", str(obj), module + ".lean"])
        assert obj.is_file()
        source_records.append({**entry, "bytes": len(raw), "olean_sha256": digest(obj.read_bytes())})

    audit_raw = (evidence / request["type_audit"]["path"]).read_bytes()
    assert digest(audit_raw) == request["type_audit"]["sha256"]
    (formal / "DonorAuditA0bd.lean").write_bytes(audit_raw)
    (archived / "DonorAuditA0bd.lean").write_bytes(audit_raw)
    audit_messages = run("fresh-import-type-and-axiom-audit", ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--json", "DonorAuditA0bd.lean"])
    observed_audits = {}
    for item in audit_messages:
        data = str(item.get("data", ""))
        match = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
        if match:
            observed_audits[match.group(1)] = sorted(x.strip() for x in match.group(2).split(",") if x.strip())
        match = re.search(r"'([^']+)' does not depend on any axioms", data)
        if match:
            observed_audits[match.group(1)] = []
    assert set(observed_audits) == set(request["audits"]), observed_audits
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert all(set(v) <= allowed for v in observed_audits.values())
    receipt = {"schema": "e1052-donor-a0bd-native-v1", "session": request["session"],
               "scope": "Donor odd-exponent divisor, uniqueness, multiplicity and fixed-order normal-form support lemmas; not the registered parent",
               "evidence_commit": observed, "request_sha256": digest(raw_request),
               "formal_commit": request["formal_commit"], "mathlib_commit": request["mathlib_commit"],
               "lean_version": (results / "lean-version.txt").read_text().strip(),
               "sources": source_records, "commands": commands, "axioms": observed_audits,
               "all_commands_exit_zero": True, "warnings": [], "success": True,
               "official_stock_verdict": None, "independent_leanchecker_run": False}
    (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2), flush=True)


if __name__ == "__main__":
    main()
