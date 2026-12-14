#!/usr/bin/env python3
"""Dedicated row649 hosted wrapper; no changes to frozen rows643/646."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time
import traceback
from datetime import datetime, timezone

SESSION = "sess-20261214-0603-7a76"
CONTROL = Path(__file__).resolve().parent
ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
WORK = ROOT / "ci-work"
PINS = {
    "runtime_bootstrap.py": "fd857fbeaa40e37bc6b0c49f944a0dde7146748cea9bf1dc55aa69c27b883c66",
    "reconstruct.py": "3055f989ff636cc38d85349654a35bbba10c86143d3df5e78d445761576c4852",
    "publish.py": "87a607d081b6413df233dff1a687e383c7b51418c3689470fbeca4eaba389c12",
    "source-origins.json": "7a139219fa8fe33c5226070a81a9a7c7a341831f63f9191b543b340ded6acca6",
    "Row649Contract.lean": "a1d483bbdf7909971ebf833919ca9ceba11745ee255ef6ad836d75f6ab7a9177",
    "prior-failure-summary.json": "bd8c9050b9fa8166a4edc3bd2808e08bb01be57693e62934f8532682f9149e33",
    "request.json": "2db4a54b04d42716661fd9313b2ba360f96e59c41be344ba0d29127a7c144322",
}


def utc():
    return datetime.now(timezone.utc).isoformat()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def package_readable_lean(shared, summary):
    # Reuse the reviewed packaging algorithm unchanged.
    shared.package(summary)
    publication = WORK / "publication"
    readable = []
    # Also expose EVERY generated Lean source, including the canonical audit
    # module, directly in Git while retaining all objects inside the bundle.
    for source in sorted((WORK / "row649").rglob("*.lean")):
        if not source.is_file():
            continue
        require(not source.is_symlink(), "Lean evidence source is a symlink")
        relative = source.relative_to(WORK)
        target = publication / "readable-lean" / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        readable.append({"path": str(target.relative_to(publication)),
                         "bytes": target.stat().st_size, "sha256": digest(target)})
    write_json(publication / "readable-lean-index.json", readable)
    files = [path for path in sorted(publication.rglob("*"))
             if path.is_file() and path != publication / "SHA256SUMS"]
    (publication / "SHA256SUMS").write_text(
        "".join(digest(path) + "  " + str(path.relative_to(publication)) + "\n" for path in files))


def main():
    require(not WORK.exists(), "Refusing to overwrite a previous hosted run")
    WORK.mkdir()
    (WORK / "setup-logs").mkdir()
    (WORK / "controls").mkdir()
    summary = {
        "session_id": SESSION, "run_id": os.environ["GITHUB_RUN_ID"],
        "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "workflow_commit": os.environ["GITHUB_SHA"],
        "status": "failed", "started_utc": utc(),
        "scope": "New hosted reconstruction of exact original row649 only; no old-archive recovery, whole-H3, stock or upstream verdict.",
        "resource_limits": {"per_command_seconds": 300, "memory_mib": 3500, "outer_row_seconds": 7200},
        "rows": [{"row": 649, "status": "failed"}],
    }
    row = summary["rows"][0]
    shared = None
    process = None
    observed = set()
    try:
        for filename, expected in PINS.items():
            require(digest(CONTROL / filename) == expected, "Changed reviewed control: " + filename)
        for source in sorted(CONTROL.iterdir()):
            if source.is_file() and source.suffix in {".py", ".json", ".md", ".yml", ".lean"}:
                shutil.copyfile(source, WORK / "controls" / source.name)
        request = json.loads((CONTROL / "request.json").read_text())
        require(request == {"enabled": True, "request_id": "row649-hosted-reconstruction-7a76-v1",
                            "rows": [649], "session_id": SESSION}, "Unexpected or disabled request")
        spec = importlib.util.spec_from_file_location("shared_bootstrap", CONTROL / "runtime_bootstrap.py")
        shared = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(shared)
        runtime, _, receipt = shared.prepare_runtime()
        summary["runtime_prepare"] = receipt
        argv = [sys.executable, "-I", "-u", str(CONTROL / "reconstruct.py"),
                "--toolchain", str(runtime), "--runtime-manifest", str(WORK / "runtime-manifest.json"),
                "--runner", str(WORK / "verify.py"), "--output", str(WORK / "row649")]
        row.update({"argv": argv, "cwd": str(ROOT), "started_utc": utc(), "outer_wall_seconds": 7200})
        write_json(WORK / "summary.json", summary)
        # GITHUB_WORKSPACE is needed by the hash-bound shared bootstrap import.
        # GITHUB_TOKEN is used only for immutable input retrieval. The child
        # deliberately strips GitHub credentials from every Lean environment.
        with (WORK / "row649.stdout").open("wb") as stdout, (WORK / "row649.stderr").open("wb") as stderr:
            process = subprocess.Popen(argv, cwd=ROOT, env=os.environ.copy(),
                                       stdout=stdout, stderr=stderr, start_new_session=True)
            deadline = time.monotonic() + 7200
            while True:
                observed = shared.descendants(observed | {process.pid})
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    row["outer_timeout"] = True
                    row["descendant_cleanup"] = shared.terminate_tree(process, observed)
                    row["exit_code"] = process.returncode
                    raise RuntimeError("Outer 7200-second row649 budget exceeded; per-command caps unchanged")
                try:
                    code = process.wait(timeout=min(20, remaining))
                    break
                except subprocess.TimeoutExpired:
                    current = WORK / "row649/canonical/commands.json"
                    if current.exists():
                        try:
                            commands = json.loads(current.read_text())
                            print("Row649 canonical commands", len(commands),
                                  commands[-1]["label"], commands[-1]["status"], flush=True)
                        except (ValueError, IndexError, KeyError):
                            pass
                    else:
                        print("Row649 is preparing pinned inputs or untrusted cursor data", flush=True)
        row["exit_code"] = code
        result_path = WORK / "row649/reconstruction-result.json"
        require(result_path.is_file(), "No reconstruction receipt")
        reconstruction = json.loads(result_path.read_text())
        canonical_path = WORK / "row649/canonical/result.json"
        require(canonical_path.is_file(), "No canonical row649 receipt")
        canonical = json.loads(canonical_path.read_text())
        require(code == 0 and reconstruction["status"] == "passed" and canonical["status"] == "passed",
                "Row649 reconstruction or canonical gate failed")
        require(canonical["commands_total"] == canonical["commands_passed"] == 61 and
                len(canonical["axiom_reports"]) == 45, "Incomplete canonical row649 coverage")
        require(canonical["source_manifest_sha256"] == reconstruction["canonical_manifest_sha256"] and
                canonical["runner_sha256"] == shared.RUNNER_SHA and
                canonical["runtime_manifest_sha256"] == shared.RUNTIME_SHA and
                canonical.get("finished_utc"), "Canonical identities differ")
        require(reconstruction["run_kind"] == "NEW_HOSTED_RECONSTRUCTION" and
                reconstruction["prior_archive_recovered"] is False, "Wrong reconstruction provenance")
        require(canonical["stock_checker_verdict"] is None and canonical["upstream_publication"] is None,
                "Out-of-scope result")
        for filename, expected in PINS.items():
            require(digest(CONTROL / filename) == expected, "Control changed during run: " + filename)
        row.update({"status": "passed", "canonical_receipt_sha256": digest(canonical_path),
                    "reconstruction_receipt_sha256": digest(result_path)})
        summary["status"] = "passed"
    except BaseException as exc:
        summary["status"] = row["status"] = "failed"
        summary["failure"] = type(exc).__name__ + ": " + str(exc)
        summary["traceback"] = traceback.format_exc()
        if process is not None and shared is not None and "descendant_cleanup" not in row:
            if process.poll() is None or observed:
                row["descendant_cleanup"] = shared.terminate_tree(process, observed)
                row["exit_code"] = process.returncode
        if row.get("descendant_cleanup", {}).get("running_survivors"):
            summary["unsafe_to_continue"] = True
    finally:
        row["finished_utc"] = summary["finished_utc"] = utc()
        write_json(WORK / "summary.json", summary)
        if shared is not None:
            package_readable_lean(shared, summary)
        else:
            # If pin validation failed before the shared packager could load,
            # retain only the failure summary and available controls.
            publication = WORK / "publication"
            publication.mkdir()
            shutil.copyfile(WORK / "summary.json", publication / "summary.json")
            shutil.copytree(WORK / "controls", publication / "controls")
            files = [path for path in sorted(publication.rglob("*")) if path.is_file()]
            (publication / "SHA256SUMS").write_text(
                "".join(digest(path) + "  " + str(path.relative_to(publication)) + "\n" for path in files))
    return 0 if summary["status"] == "passed" else 1


def interrupted(signum, _frame):
    raise InterruptedError(f"Received signal {signum}")


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    sys.exit(main())
