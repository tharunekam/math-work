#!/usr/bin/env python3
"""Fail-closed hosted replay of the generic framework and two numerical pilots.

The immutable request binds source bytes and the exact upstream environment.
All subprocesses run sequentially. This script never activates a workflow.
"""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
if sys.flags.optimize:
    raise RuntimeError("Optimized Python would disable subordinate assertion gates")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from common import Recorder, binding, relative, require_binding, utc, write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--runtime", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    repo = args.repository.resolve()
    request = json.loads(args.request.read_bytes())
    runtime = json.loads(args.runtime.read_bytes())
    pins = json.loads((HERE / "pins.json").read_bytes())
    rec = Recorder(args.output)
    result = dict(status="running", session_id="sess-20261214-0603-1a4f",
        scope="Generic certificate framework and two conditional numerical pilots only",
        full_d0_donor_verdict=None, registered_stock_verdict=None,
        started_at_utc=utc(), request=binding(args.request), runtime=binding(args.runtime),
        github_run=os.environ.get("GITHUB_RUN_ID"),
        github_run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
        github_control_commit=os.environ.get("GITHUB_SHA"))
    (rec.root / "request.json").write_bytes(args.request.read_bytes())
    (rec.root / "prepared-runtime.json").write_bytes(args.runtime.read_bytes())
    (rec.root / "executed-run_pilot.py").write_bytes(Path(__file__).read_bytes())
    try:
        assert request["schema_version"] == 1 and request["kind"] == "E128_D0_NUMERIC_PILOTS"
        assert request["alpha"] == "2/5" and request["status"] == "SOURCE_FROZEN_PENDING_LEAN"
        assert re.fullmatch(r"[0-9a-f]{40}", request["source_commit"])
        assert request["pins"] == binding(HERE / "pins.json") == runtime["pins"]
        assert runtime["status"] == "prepared" and runtime["package_revisions"] == pins["packages"]
        for item in request["control_files"]:
            require_binding(relative(HERE, item["path"]), item)
        _, output, _ = rec.run("source-revision", ["git", "rev-parse", "HEAD"], cwd=repo)
        assert output.decode().strip() == request["source_commit"]
        result["source_commit"] = request["source_commit"]
        for item in request["source_files"]:
            require_binding(relative(repo, item["path"]), item)
        decoded_packet = gzip.decompress(relative(repo, request["packet"]["path"]).read_bytes())
        assert hashlib.sha256(decoded_packet).hexdigest() == request["packet"]["decoded_sha256"]
        assert len(decoded_packet) == request["packet"]["decoded_bytes"]
        assert request["packet"]["decoded_sha256"] == "ed9dc7db9b51b3606e264586256c94ea2a9a6d721ee5a0d4a523e2f5467c4a58"
        compiler, kernel = Path(runtime["compiler"]), Path(runtime["checker"])
        require_binding(compiler, runtime["binaries"]["lean"])
        require_binding(kernel, runtime["binaries"]["leanchecker"])
        formal = Path(runtime["formal_directory"])
        local_env = {
            "compiler": str(compiler), "kernel_checker": str(kernel),
            "formal_directory": str(formal),
            "PATH": runtime["vars"]["PATH"], "LEAN_PATH": runtime["vars"]["LEAN_PATH"],
            "MATHLIB_CACHE_DIR": str(formal / ".cache/mathlib"),
        }
        environment = rec.root / "local-env.json"
        write_json(environment, local_env)
        manifest = rec.root / "numeric-manifest.json"
        write_json(manifest, request["numeric_manifest"])
        generic = repo / "verification/erdos128/session-1a4f/verification/generic/check.py"
        numeric = repo / "verification/erdos128/session-1a4f/verification/numeric/run.py"
        generic_out, numeric_out = rec.root / "generic", rec.root / "numeric"
        rec.run("generic-strict-kernel-type-axioms", [sys.executable, "-I", generic,
            "--repository", repo, "--environment", environment, "--output", generic_out],
            cwd=repo, timeout=5400)
        generic_verdict = json.loads((generic_out / "verdict.json").read_bytes())
        assert generic_verdict["status"] == "passed"
        rec.run("pilots-strict-kernel-literal-types-axioms", [sys.executable, "-I", numeric,
            "--repository", repo, "--environment", environment, "--manifest", manifest,
            "--generic-receipt", generic_out / "verdict.json", "--output", numeric_out,
            "--jobs", "1", "--timeout", "1800"], cwd=repo, timeout=5400)
        numeric_verdict = json.loads((numeric_out / "verdict.json").read_bytes())
        assert numeric_verdict["status"] == "passed"
        expected_modules = {x["module"] for x in request["numeric_manifest"]["modules"]}
        assert set(numeric_verdict["modules"]) == expected_modules
        assert all(x["status"] == "passed" for x in numeric_verdict["modules"].values())
        assert set(numeric_verdict["named_axioms"]) == set(request["numeric_manifest"]["audit_names"])
        for item in request["source_files"]:
            require_binding(relative(repo, item["path"]), item)
        result.update(status="passed", generic_receipt=binding(generic_out / "verdict.json"),
            numeric_receipt=binding(numeric_out / "verdict.json"),
            checked_pilot_paths=request["pilot_paths"],
            all_required_numeric_modules=sorted(expected_modules),
            named_axioms=numeric_verdict["named_axioms"])
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
