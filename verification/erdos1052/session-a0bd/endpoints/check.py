#!/usr/bin/env python3
"""Replay the original unitary endpoint applications on the pinned Linux runtime."""

from pathlib import Path
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import time


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def diagnostics(raw):
    items = []
    for line in raw.decode("utf-8", errors="replace").splitlines():
        try:
            item = json.loads(line)
        except ValueError:
            continue
        if isinstance(item, dict):
            items.append(item)
    return items


def main():
    evidence, formal, canonical, results = map(lambda p: Path(p).resolve(), sys.argv[1:])
    results.mkdir(parents=True, exist_ok=True)
    area = evidence / "verification/erdos1052/session-a0bd/endpoints"
    raw_request = (area / "request.json").read_bytes()
    request = json.loads(raw_request)
    (results / "request.json").write_bytes(raw_request)
    receipt = {
        "schema": "e1052-original-endpoints-a0bd-v1",
        "session": request["session"],
        "scope": "Eight original-predicate endpoint applications; not the registered parent",
        "status": "running", "success": False,
        "request_sha256": sha(raw_request), "heads": {}, "sources": [],
        "commands": [], "objects": [], "inherited_diagnostics": [], "axioms": {},
        "official_stock_verdict": None, "independent_leanchecker_run": False,
    }
    object_paths = []

    def save():
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def git(repo, *args):
        return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()

    def check(label, args, strict=False, timeout=600):
        begin = time.monotonic()
        stdout_path = results / (label + ".stdout")
        stderr_path = results / (label + ".stderr")
        timed_out = False
        cleanup = None
        # Direct files preserve partial output even if a subprocess times out.
        # The fresh session makes the process group exclusive to this command.
        with stdout_path.open("wb") as stdout_file, stderr_path.open("wb") as stderr_file:
            process = subprocess.Popen(args, cwd=formal, stdout=stdout_file,
                stderr=stderr_file, start_new_session=True)
            try:
                process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                cleanup = {"process_group": process.pid, "requested_signal": "SIGKILL"}
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                    cleanup["signal_sent"] = True
                except ProcessLookupError:
                    cleanup["signal_sent"] = False
                    cleanup["reason"] = "Process group already exited"
                process.wait()
        completed = subprocess.CompletedProcess(args, process.returncode,
            stdout_path.read_bytes(), stderr_path.read_bytes())
        rec = {
            "label": label, "argv": args, "cwd": str(formal),
            "exit_code": completed.returncode,
            "elapsed_seconds": round(time.monotonic() - begin, 3),
            "stdout_sha256": sha(completed.stdout), "stderr_sha256": sha(completed.stderr),
        }
        if timed_out:
            rec["timed_out"] = True
            rec["timeout_seconds"] = timeout
            rec["timeout_cleanup"] = cleanup
        receipt["commands"].append(rec)
        messages = diagnostics(completed.stdout) + diagnostics(completed.stderr)
        warnings = [m for m in messages if m.get("severity") == "warning"]
        if warnings:
            receipt["inherited_diagnostics"].append({"label": label, "warnings": warnings})
        save()
        print(json.dumps(rec), flush=True)
        if completed.returncode:
            print(completed.stdout[-16000:].decode("utf-8", errors="replace"), flush=True)
            print(completed.stderr[-16000:].decode("utf-8", errors="replace"), flush=True)
        if timed_out:
            raise subprocess.TimeoutExpired(args, timeout,
                output=completed.stdout, stderr=completed.stderr)
        assert completed.returncode == 0, label
        assert not [m for m in messages if m.get("severity") == "error"], label
        assert not strict or not warnings, label
        return messages

    try:
        pins = {"evidence": (evidence, os.environ["GITHUB_SHA"]),
                "formal": (formal, request["formal_commit"]),
                "canonical": (canonical, request["canonical_commit"]),
                "mathlib": (formal / ".lake/packages/mathlib", request["mathlib_commit"])}
        for name, (repo, expected) in pins.items():
            actual = git(repo, "rev-parse", "HEAD")
            assert actual == expected, name
            receipt["heads"][name] = actual
        assert sha((area / "source-inventory.json").read_bytes()) == request["inventory_sha256"]
        version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=formal, text=True).strip()
        assert request["lean_commit"] in version and "4.33.1" in version
        receipt["lean_version"] = version
        actual_lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=formal, text=True).strip())
        receipt["binaries"] = {}
        for name in ["lean", "leanchecker"]:
            binary = actual_lean.with_name(name)
            assert binary.is_file(), str(binary)
            receipt["binaries"][name] = {"path": str(binary), "sha256": sha(binary.read_bytes())}
        original_problem = formal / request["formal_source"]["path"]
        raw = original_problem.read_bytes()
        assert sha(raw) == request["formal_source"]["sha256"]
        assert blob(raw) == request["formal_source"]["git_blob"]
        (results / "formal-1052.lean").write_bytes(raw)
        archive = results / "sources"
        archive.mkdir(exist_ok=True)
        for entry in request["modules"]:
            repo = evidence if entry["repository"] == "evidence" else canonical
            raw = (repo / entry["path"]).read_bytes()
            assert sha(raw) == entry["sha256"] and blob(raw) == entry["git_blob"], entry["module"]
            assert git(repo, "rev-parse", "HEAD:" + entry["path"]) == entry["git_blob"]
            module = entry["module"]
            assert re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", module)
            relative = Path(module.replace(".", "/") + ".lean")
            for base in [formal, archive]:
                target = base / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
            receipt["sources"].append({**entry, "bytes": len(raw)})
        save()
        check("build-original-1052", ["lake", "build", request["formal_build_target"]])
        for entry in request["modules"]:
            module = entry["module"]
            relative = module.replace(".", "/")
            obj = formal / ".lake/build/lib/lean" / (relative + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            args = ["lake", "env", "lean", "-j1", "-DElab.async=false", "--json"]
            if entry["strict"]:
                args.append("-DwarningAsError=true")
            args += ["-o", str(obj), relative + ".lean"]
            check("compile-" + module, args, strict=entry["strict"])
            assert obj.is_file()
            # Preserve auxiliary private/server objects used by `import all` too.
            for output in sorted(obj.parent.glob(obj.name + "*")):
                if output.is_file():
                    rel = output.relative_to(formal / ".lake/build/lib/lean")
                    raw = output.read_bytes()
                    receipt["objects"].append({"path": str(rel), "bytes": len(raw), "sha256": sha(raw)})
                    object_paths.append((output, str(rel)))
            save()
        audit_raw = (evidence / request["type_audit"]["path"]).read_bytes()
        assert sha(audit_raw) == request["type_audit"]["sha256"]
        (formal / "EndpointAuditA0bd.lean").write_bytes(audit_raw)
        (archive / "EndpointAuditA0bd.lean").write_bytes(audit_raw)
        messages = check("fresh-type-and-axiom-audit", ["lake", "env", "lean", "-j1",
            "-DElab.async=false", "-DwarningAsError=true", "--json", "EndpointAuditA0bd.lean"], strict=True)
        observed = {}
        for item in messages:
            data = str(item.get("data", ""))
            found = re.search(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
            if found:
                observed[found.group(1)] = sorted(x.strip() for x in found.group(2).split(",") if x.strip())
            found = re.search(r"'([^']+)' does not depend on any axioms", data)
            if found:
                observed[found.group(1)] = []
        assert set(observed) == set(request["audits"]), observed
        assert all(set(v) <= {"propext", "Classical.choice", "Quot.sound"} for v in observed.values())
        receipt["axioms"] = observed
        save()
        for module in request["kernel_modules"]:
            check("kernel-" + module, ["lake", "env", receipt["binaries"]["leanchecker"]["path"],
                "--fresh", "-v", module], timeout=1800)
        receipt["independent_leanchecker_run"] = True
        receipt["success"] = True
        receipt["status"] = "passed"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
        raise
    finally:
        if object_paths:
            archive_path = results / "native-objects.tar.gz"
            with tarfile.open(archive_path, "w:gz") as out:
                for source, name in object_paths:
                    out.add(source, arcname=name, recursive=False)
            raw = archive_path.read_bytes()
            receipt["object_archive"] = {"path": archive_path.name, "bytes": len(raw), "sha256": sha(raw)}
        save()
        print(json.dumps({"status": receipt["status"], "success": receipt["success"],
                          "commands": len(receipt["commands"]), "objects": len(receipt["objects"])}), flush=True)


if __name__ == "__main__":
    main()
