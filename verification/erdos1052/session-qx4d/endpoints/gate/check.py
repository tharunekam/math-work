#!/usr/bin/env python3
"""Compile the minimal endpoint sources and replay one full fresh kernel gate.

Session: sess-20261214-0559-qx4d. No objects from a previous run are reused.
Two successful, source-identical matrix lanes are required for the full gate.
This research verification never represents an official stock-checker verdict.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import re
import signal
import subprocess
import sys
import tarfile
import time
import traceback

SESSION = "sess-20261214-0559-qx4d"
ORIGINAL = "799c7dd7f2886677f1eb020a5b80d16c00c88f06"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
AREA = "verification/erdos1052/session-qx4d/endpoints/gate"
OLD_AREA = "verification/erdos1052/session-a0bd/endpoints"
OLD_REQUEST_BLOB = "9fcdfefdba9bd877892af0b4428ef52fff0257f3"
AUDIT_BLOB = "d42f43505f749baf4b6fda39cdc56ba6b1a70007"
AUDIT_SHA = "64c5677632c705ab078c8ed1d8e226b654613a8bd50c3a9e738b5e4fcd6ea22b"
FORMAL_MANIFEST_SHA = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
CORE = [
    "DirectReturnBounds", "EndpointSieve", "PowerResidues", "FiniteCapacity",
    "DyadicOrder", "EndpointDyadicPrimes", "ReturnPower", "ReturnTimes",
    "OrderDivisors", "SeedReturns", "IntermediatePrimes", "SuccessorExclusions",
    "FactoredUnitary", "SecondPrimes", "SurvivingBounds", "NextSeedBounds",
]
ROOT = "OMAReductions.R_Erdos1052_erdos_1052_R1"
MODULES = CORE + [
    ROOT, "EndpointFoundationQx4d", "UnitaryOrdinaryPaths",
    "Unitary53OddPaths", "UnitaryEndpointExclusions", "UnitaryNextSeedBounds",
]
TARGETS = ["UnitaryEndpointExclusions", "UnitaryNextSeedBounds"]
NEW = {
    name: "lemmas/E1052SessionQx4d/" + name + ".lean"
    for name in ["EndpointFoundationQx4d", "UnitaryOrdinaryPaths", "UnitaryNextSeedBounds"]
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def safe_path(value):
    p = PurePosixPath(value)
    assert value and not p.is_absolute() and ".." not in p.parts and "\\" not in value
    return Path(*p.parts)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def messages(raw):
    result = []
    for line in raw.decode("utf-8", errors="replace").splitlines():
        try:
            item = json.loads(line)
        except ValueError:
            continue
        if isinstance(item, dict):
            result.append(item)
    return result


def main():
    parser = argparse.ArgumentParser()
    for name in ["evidence", "original", "formal", "canonical", "results"]:
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--module", required=True, choices=TARGETS)
    args = parser.parse_args()
    evidence, original, formal, canonical, results = (
        getattr(args, name).resolve()
        for name in ["evidence", "original", "formal", "canonical", "results"]
    )
    results.mkdir(parents=True, exist_ok=True)
    request_path = evidence / AREA / "request.json"
    request_raw = request_path.read_bytes()
    request = json.loads(request_raw)
    repos = {"evidence": evidence, "original": original, "canonical": canonical}
    receipt = {
        "schema": "e1052-endpoint-minimal-qx4d-lane-v1", "session": SESSION,
        "scope": "Original-predicate endpoint applications; not the registered parent",
        "module": args.module, "required_kernel_modules": TARGETS,
        "status": "running", "success": False, "errors": [],
        "request_sha256": sha(request_raw), "request_git_blob": blob(request_raw),
        "sources": [], "commands": [], "objects": [], "axioms": {},
        "inherited_diagnostics": [], "passed_kernel_modules": [],
        "official_stock_verdict": None, "complete_two_module_gate": False,
        "old_native_objects_reused": False,
    }
    object_paths = []
    staged_paths = []
    tracked = []
    binaries = {}
    passed = False

    def save():
        (results / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def check(label, argv, strict=False, timeout=600):
        start = time.monotonic()
        out = results / (label + ".stdout")
        err = results / (label + ".stderr")
        timed_out = False
        cleanup = None
        with out.open("wb") as stdout_file, err.open("wb") as stderr_file:
            proc = subprocess.Popen(argv, cwd=formal, stdout=stdout_file,
                                    stderr=stderr_file, start_new_session=True)
            try:
                proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                cleanup = {"process_group": proc.pid, "requested_signal": "SIGKILL"}
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                    cleanup["signal_sent"] = True
                except ProcessLookupError:
                    cleanup["signal_sent"] = False
                proc.wait()
        stdout, stderr = out.read_bytes(), err.read_bytes()
        rec = {
            "label": label, "argv": argv, "cwd": str(formal),
            "exit_code": proc.returncode,
            "elapsed_seconds": round(time.monotonic() - start, 3),
            "stdout_sha256": sha(stdout), "stderr_sha256": sha(stderr),
            "timeout_seconds": timeout, "timed_out": timed_out,
        }
        if cleanup is not None:
            rec["timeout_cleanup"] = cleanup
        receipt["commands"].append(rec)
        observed = messages(stdout) + messages(stderr)
        warnings = [m for m in observed if m.get("severity") == "warning"]
        if warnings:
            receipt["inherited_diagnostics"].append({"label": label, "warnings": warnings})
        save()
        print(json.dumps(rec), flush=True)
        if timed_out or proc.returncode:
            print(stdout[-16000:].decode("utf-8", errors="replace"), flush=True)
            print(stderr[-16000:].decode("utf-8", errors="replace"), flush=True)
        assert not timed_out, label + ": timed out"
        assert proc.returncode == 0, label + ": nonzero exit"
        assert not [m for m in observed if m.get("severity") == "error"], label
        assert not strict or not warnings, label + ": warning"
        return observed

    def binding(repo_name, path, expected_sha=None, expected_blob=None):
        repo = repos[repo_name] if repo_name in repos else formal
        raw = (repo / safe_path(path)).read_bytes()
        actual_blob = git(repo, "rev-parse", "HEAD:" + path)
        assert blob(raw) == actual_blob, path
        assert expected_sha is None or sha(raw) == expected_sha, path
        assert expected_blob is None or actual_blob == expected_blob, path
        return {"repository": repo_name, "path": path, "bytes": len(raw),
                "sha256": sha(raw), "git_blob": actual_blob}

    def staged_snapshot():
        return [{"path": str(path.relative_to(formal)), "bytes": path.stat().st_size,
                 "sha256": sha(path.read_bytes()), "git_blob": blob(path.read_bytes())}
                for path in staged_paths]

    def snapshot():
        expected_heads = {
            "evidence": os.environ["GITHUB_SHA"], "original": ORIGINAL,
            "canonical": request["canonical_commit"], "formal": FORMAL,
            "mathlib": MATHLIB,
        }
        head_repos = {**repos, "formal": formal, "mathlib": formal / ".lake/packages/mathlib"}
        heads = {name: git(repo, "rev-parse", "HEAD") for name, repo in head_repos.items()}
        assert heads == expected_heads
        manifest_raw = (formal / "lake-manifest.json").read_bytes()
        assert sha(manifest_raw) == FORMAL_MANIFEST_SHA
        packages = {}
        for package in json.loads(manifest_raw)["packages"]:
            actual = git(formal / ".lake/packages" / package["name"], "rev-parse", "HEAD")
            assert actual == package["rev"], package["name"]
            packages[package["name"]] = actual
        return {
            "heads": heads, "package_pins": packages,
            "files": [binding(*item) for item in tracked],
            "binaries": {name: {"path": str(path), "sha256": sha(path.read_bytes())}
                         for name, path in binaries.items()},
        }

    save()
    try:
        assert request["schema"] == "e1052-endpoint-minimal-qx4d-request-v1"
        assert request["state"] == "READY" and request["session"] == SESSION
        assert request["original_commit"] == ORIGINAL
        assert request["formal_commit"] == FORMAL and request["mathlib_commit"] == MATHLIB
        assert request["lean_commit"] == LEAN
        assert request["lean_toolchain"] == "leanprover/lean4:v4.33.1"
        assert re.fullmatch(r"[0-9a-f]{40}", request["canonical_commit"])
        assert request["kernel_modules"] == TARGETS
        assert request["kernel_timeout_seconds"] == 7200
        assert [x["module"] for x in request["modules"]] == MODULES

        old_raw = (original / OLD_AREA / "request.json").read_bytes()
        assert blob(old_raw) == OLD_REQUEST_BLOB
        old = json.loads(old_raw)
        old_modules = {x["module"]: x for x in old["modules"]}
        assert request["formal_source"] == old["formal_source"]
        assert request["formal_build_target"] == old["formal_build_target"]
        assert request["audits"] == old["audits"]
        assert request["type_audit"] == {
            "repository": "original", "path": OLD_AREA + "/type-audit.lean",
            "sha256": AUDIT_SHA, "git_blob": AUDIT_BLOB,
        }
        tracked.extend([
            ("evidence", AREA + "/check.py"),
            ("evidence", AREA + "/request.json"),
            ("original", OLD_AREA + "/request.json", None, OLD_REQUEST_BLOB),
            ("original", OLD_AREA + "/type-audit.lean", AUDIT_SHA, AUDIT_BLOB),
            ("formal", request["formal_source"]["path"],
             request["formal_source"]["sha256"], request["formal_source"]["git_blob"]),
            ("formal", "lake-manifest.json", FORMAL_MANIFEST_SHA),
            ("formal", "lean-toolchain"),
        ])
        for entry in request["modules"]:
            name = entry["module"]
            assert set(entry) == {"module", "repository", "path", "sha256", "git_blob", "strict"}
            assert re.fullmatch(r"[0-9a-f]{64}", entry["sha256"])
            assert re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"])
            if name in NEW:
                assert entry["repository"] == "evidence" and entry["path"] == NEW[name]
                assert entry["strict"] is (name != "UnitaryOrdinaryPaths")
            else:
                expected = dict(old_modules[name])
                expected["repository"] = "canonical" if name == ROOT else "original"
                assert entry == expected, name
            tracked.append((entry["repository"], entry["path"], entry["sha256"], entry["git_blob"]))

        check("lean-version", ["lake", "env", "lean", "--version"])
        version = (results / "lean-version.stdout").read_text().strip()
        assert "version 4.33.1," in version and LEAN in version
        receipt["lean_version"] = version
        lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=formal, text=True).strip())
        binaries.update({"lean": lean, "leanchecker": lean.with_name("leanchecker")})
        assert all(p.is_file() for p in binaries.values())
        assert (formal / "lean-toolchain").read_text().strip() == request["lean_toolchain"]
        receipt["bindings_before"] = snapshot()
        (results / "request.json").write_bytes(request_raw)
        (results / "formal-1052.lean").write_bytes((formal / request["formal_source"]["path"]).read_bytes())
        source_archive = results / "sources"
        source_archive.mkdir(exist_ok=True)
        for entry in request["modules"]:
            relative = safe_path(entry["module"].replace(".", "/") + ".lean")
            raw = (repos[entry["repository"]] / entry["path"]).read_bytes()
            target = formal / relative
            obj = formal / ".lake/build/lib/lean" / relative.with_suffix(".olean")
            assert not target.exists() and not list(obj.parent.glob(obj.name + "*")), entry["module"]
            for target in [target, source_archive / relative]:
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(raw)
            staged_paths.append(formal / relative)
            receipt["sources"].append({**entry, "bytes": len(raw)})
        audit_raw = (original / OLD_AREA / "type-audit.lean").read_bytes()
        (formal / "EndpointAuditA0bd.lean").write_bytes(audit_raw)
        (source_archive / "EndpointAuditA0bd.lean").write_bytes(audit_raw)
        staged_paths.append(formal / "EndpointAuditA0bd.lean")
        receipt["staged_sources_before"] = staged_snapshot()
        save()
        check("build-original-1052", ["lake", "build", request["formal_build_target"]])
        for entry in request["modules"]:
            relative = entry["module"].replace(".", "/")
            obj = formal / ".lake/build/lib/lean" / (relative + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            argv = ["lake", "env", "lean", "-j1", "-DElab.async=false", "--json"]
            if entry["strict"]:
                argv.append("-DwarningAsError=true")
            argv += ["-o", str(obj), relative + ".lean"]
            check("compile-" + entry["module"], argv, strict=entry["strict"])
            assert obj.is_file()
            for output in sorted(obj.parent.glob(obj.name + "*")):
                if output.is_file():
                    relative_object = str(output.relative_to(formal / ".lake/build/lib/lean"))
                    raw = output.read_bytes()
                    receipt["objects"].append({"path": relative_object, "bytes": len(raw), "sha256": sha(raw)})
                    object_paths.append((output, relative_object))
            save()

        expected_objects = {
            module.replace(".", "/") + ".olean" + suffix
            for module in MODULES
            for suffix in (["", ".server", ".private"] if module in CORE else [""])
        }
        assert len(receipt["objects"]) == 54
        assert {x["path"] for x in receipt["objects"]} == expected_objects

        observed = check("fresh-type-and-axiom-audit",
            ["lake", "env", "lean", "-j1", "-DElab.async=false",
             "-DwarningAsError=true", "--json", "EndpointAuditA0bd.lean"], strict=True)
        assert len(observed) == 16 and all(m.get("severity") == "information" for m in observed)
        for name, item in zip(request["audits"], observed[:8], strict=True):
            text = str(item.get("data", ""))
            assert name + " :" in text and "Erdos1052.IsUnitaryPerfect n" in text
            assert "p ^ 2 ∣ n ↔ p = 53" in text
        axioms = {}
        for item in observed[8:]:
            found = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", str(item.get("data", "")))
            assert found, item
            name, values = found.groups()
            assert name not in axioms
            axioms[name] = sorted(x.strip() for x in values.split(",") if x.strip())
        assert set(axioms) == set(request["audits"])
        assert all(set(values) <= ALLOWED_AXIOMS for values in axioms.values())
        receipt["axioms"] = axioms
        save()
        check("kernel-" + args.module,
            ["lake", "env", str(binaries["leanchecker"]), "--fresh", "-v", args.module],
            timeout=7200)
        receipt["passed_kernel_modules"] = [args.module]
        passed = True
    except BaseException as error:
        receipt["errors"].append({"type": type(error).__name__, "message": str(error)})
        traceback.print_exc()
    finally:
        try:
            receipt["bindings_after"] = snapshot()
            assert receipt["bindings_after"] == receipt.get("bindings_before"), "Input identity changed"
            receipt["staged_sources_after"] = staged_snapshot()
            assert receipt["staged_sources_after"] == receipt.get("staged_sources_before"), "Staged source changed"
        except BaseException as error:
            receipt["errors"].append({"type": type(error).__name__, "message": str(error)})
            traceback.print_exc()
        try:
            for source, name in object_paths:
                item = next(x for x in receipt["objects"] if x["path"] == name)
                raw = source.read_bytes()
                assert (len(raw), sha(raw)) == (item["bytes"], item["sha256"]), name
            if object_paths:
                archive_path = results / "native-objects.tar.gz"
                with tarfile.open(archive_path, "w:gz") as archive:
                    for source, name in object_paths:
                        archive.add(source, arcname=name, recursive=False)
                raw = archive_path.read_bytes()
                receipt["object_archive"] = {"path": archive_path.name, "bytes": len(raw), "sha256": sha(raw)}
        except BaseException as error:
            receipt["errors"].append({"type": type(error).__name__, "message": str(error)})
            traceback.print_exc()
        receipt["success"] = passed and not receipt["errors"]
        receipt["status"] = "passed" if receipt["success"] else "failed"
        save()
        print(json.dumps({"status": receipt["status"], "module": args.module,
                          "commands": len(receipt["commands"]), "objects": len(receipt["objects"]),
                          "complete_two_module_gate": False}), flush=True)
    receipt_raw = (results / "receipt.json").read_bytes()
    audit_path = results / "fresh-type-and-axiom-audit.stdout"
    audit_raw = audit_path.read_bytes() if audit_path.is_file() else None
    print("QX4D_TEXT_BINDINGS " + json.dumps({
        "receipt_bytes": len(receipt_raw), "receipt_sha256": sha(receipt_raw),
        "audit_stdout_bytes": len(audit_raw) if audit_raw is not None else None,
        "audit_stdout_sha256": sha(audit_raw) if audit_raw is not None else None,
    }), flush=True)
    print("QX4D_RECEIPT_JSON_BEGIN", flush=True)
    sys.stdout.buffer.write(receipt_raw)
    sys.stdout.buffer.flush()
    print("QX4D_RECEIPT_JSON_END", flush=True)
    if audit_raw is not None:
        print("QX4D_TYPE_AXIOM_STDOUT_BEGIN", flush=True)
        sys.stdout.buffer.write(audit_raw)
        if audit_raw and not audit_raw.endswith(b"\n"):
            sys.stdout.buffer.write(b"\n")
        sys.stdout.buffer.flush()
        print("QX4D_TYPE_AXIOM_STDOUT_END", flush=True)
    else:
        print("QX4D_TYPE_AXIOM_STDOUT_MISSING", flush=True)
    return 0 if receipt["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
