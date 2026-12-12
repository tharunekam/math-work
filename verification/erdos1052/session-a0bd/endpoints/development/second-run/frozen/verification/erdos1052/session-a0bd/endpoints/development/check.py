#!/usr/bin/env python3
"""Develop two application proofs using authenticated prior dependency objects.

This is deliberately separate from the full thirty-module acceptance driver.
It never claims a fresh kernel traversal or completion of the endpoint scope.
"""

from pathlib import Path, PurePosixPath
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
import time


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def main():
    evidence, formal, previous, results = [Path(p).resolve() for p in sys.argv[1:]]
    results.mkdir(parents=True, exist_ok=True)
    area = evidence / "verification/erdos1052/session-a0bd/endpoints/development"
    raw_request = (area / "request.json").read_bytes()
    request = json.loads(raw_request)
    (results / "request.json").write_bytes(raw_request)
    receipt = {"schema": "e1052-endpoint-development-a0bd-v1", "session": request["session"],
        "status": "running", "development_compile_passed": False,
        "full_endpoint_acceptance": False, "independent_leanchecker_run": False,
        "official_stock_verdict": None, "evidence_commit": os.environ["GITHUB_SHA"],
        "commands": [], "reused_objects": [], "axioms": {}}

    def git(repo):
        return subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()

    def save():
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def command(label, argv, strict=False):
        started = time.monotonic()
        proc = subprocess.run(argv, cwd=formal, capture_output=True, timeout=600)
        (results / (label + ".stdout")).write_bytes(proc.stdout)
        (results / (label + ".stderr")).write_bytes(proc.stderr)
        row = {"label": label, "argv": argv, "cwd": str(formal), "exit_code": proc.returncode,
            "seconds": round(time.monotonic() - started, 3),
            "stdout_sha256": sha(proc.stdout), "stderr_sha256": sha(proc.stderr)}
        receipt["commands"].append(row)
        save()
        print(json.dumps(row), flush=True)
        if proc.returncode:
            print(proc.stdout.decode(errors="replace"), flush=True)
            print(proc.stderr.decode(errors="replace"), flush=True)
        assert proc.returncode == 0, label
        messages = []
        for line in (proc.stdout + b"\n" + proc.stderr).decode(errors="replace").splitlines():
            try:
                item = json.loads(line)
            except ValueError:
                continue
            if isinstance(item, dict):
                messages.append(item)
        assert not any(m.get("severity") == "error" for m in messages), label
        assert not strict or not any(m.get("severity") == "warning" for m in messages), label
        return messages

    try:
        assert git(evidence) == os.environ["GITHUB_SHA"]
        assert git(formal) == request["formal_commit"]
        assert git(formal / ".lake/packages/mathlib") == request["mathlib_commit"]
        version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal, text=True).strip()
        assert request["lean_commit"] in version and "4.33.1" in version
        receipt["lean_version"] = version
        prior_raw = (previous / "receipt.json").read_bytes()
        assert sha(prior_raw) == request["prior_receipt_sha256"]
        prior = json.loads(prior_raw)
        assert prior["heads"]["evidence"] == request["prior_source_commit"]
        assert prior["heads"]["formal"] == request["formal_commit"]
        assert prior["heads"]["mathlib"] == request["mathlib_commit"]
        assert len(prior["commands"]) == 30
        assert all(c["exit_code"] == 0 for c in prior["commands"][:29])
        assert prior["commands"][-1]["exit_code"] == 1
        assert prior["commands"][-1]["label"] == "compile-UnitaryEndpointExclusions"
        actual_lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=formal, text=True).strip())
        assert sha(actual_lean.read_bytes()) == prior["binaries"]["lean"]["sha256"]
        receipt["prior_receipt_sha256"] = sha(prior_raw)
        receipt["prior_run_id"] = request["prior_run_id"]
        dependencies = request["dependencies"]
        assert len(dependencies) == 28
        assert [s["module"] for s in prior["sources"][:28]] == [s["module"] for s in dependencies]
        for entry in dependencies:
            rel = entry["module"].replace(".", "/") + ".lean"
            raw = (previous / "sources" / rel).read_bytes()
            assert sha(raw) == entry["sha256"] and blob(raw) == entry["git_blob"], rel
            dst = formal / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_bytes(raw)
        obj_dir = formal / ".lake/build/lib/lean"
        obj_dir.mkdir(parents=True, exist_ok=True)
        tar_path = previous / "native-objects.tar.gz"
        with tar_path.open("rb") as stream:
            assert hashlib.file_digest(stream, "sha256").hexdigest() == request["prior_archive_sha256"]
        allowed = {o["path"]: o for o in prior["objects"]}
        assert len(allowed) == len(prior["objects"]) == 60
        bases = {e["module"].replace(".", "/") + ".olean" for e in dependencies}
        assert all(b in allowed for b in bases)
        assert all(any(name == b or name.startswith(b + ".") for b in bases) for name in allowed)
        seen = set()
        with tarfile.open(tar_path, "r:gz") as archive:
            for member in archive:
                rel = PurePosixPath(member.name)
                assert member.isfile() and not rel.is_absolute() and ".." not in rel.parts
                assert "\\" not in member.name and member.name in allowed and member.name not in seen
                seen.add(member.name)
                raw = archive.extractfile(member).read()
                expected = allowed[member.name]
                assert len(raw) == expected["bytes"] and sha(raw) == expected["sha256"]
                dst = obj_dir / member.name
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes(raw)
                receipt["reused_objects"].append(expected)
        assert seen == set(allowed)
        save()
        command("build-original-1052", ["lake", "build", "FormalConjectures.ErdosProblems.«1052»"])
        sources = results / "sources"
        sources.mkdir(exist_ok=True)
        for entry in request["candidates"]:
            raw = (evidence / entry["path"]).read_bytes()
            assert sha(raw) == entry["sha256"] and blob(raw) == entry["git_blob"]
            filename = entry["module"] + ".lean"
            (formal / filename).write_bytes(raw)
            (sources / filename).write_bytes(raw)
            command("compile-" + entry["module"], ["lake", "env", "lean", "-j1", "-DElab.async=false",
                "--json", "-DwarningAsError=true", "-o", str(obj_dir / (entry["module"] + ".olean")), filename], True)
        audit = (evidence / request["type_audit"]["path"]).read_bytes()
        assert sha(audit) == request["type_audit"]["sha256"]
        (formal / "EndpointAuditA0bd.lean").write_bytes(audit)
        (sources / "EndpointAuditA0bd.lean").write_bytes(audit)
        messages = command("fresh-type-and-axiom-audit", ["lake", "env", "lean", "-j1", "-DElab.async=false",
            "-DwarningAsError=true", "--json", "EndpointAuditA0bd.lean"], True)
        axioms = {}
        for item in messages:
            data = str(item.get("data", ""))
            match = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
            if match:
                axioms[match[1]] = sorted(s.strip() for s in match[2].split(",") if s.strip())
            match = re.search(r"'([^']+)' does not depend on any axioms", data)
            if match:
                axioms[match[1]] = []
        assert set(axioms) == set(request["audits"])
        assert all(set(v) <= {"propext", "Classical.choice", "Quot.sound"} for v in axioms.values())
        receipt["axioms"] = axioms
        receipt["development_compile_passed"] = True
        receipt["status"] = "development-passed-full-gate-pending"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
        raise
    finally:
        save()
        print(json.dumps({"status": receipt["status"], "full_endpoint_acceptance": False}), flush=True)


if __name__ == "__main__":
    main()
