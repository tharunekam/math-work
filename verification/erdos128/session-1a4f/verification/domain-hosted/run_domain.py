#!/usr/bin/env python3
"""Source-bound hosted gate for conditional D0 domain semantics only."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys

sys.dont_write_bytecode = True
if sys.flags.optimize:
    raise RuntimeError("Optimized Python would disable subordinate assertion gates")
HERE = Path(__file__).resolve().parent
PREFIX = "verification/erdos128/session-1a4f/verification/"
COMMON_BLOB = "64db92112a918ce8772be3b557944fd5eef1d6f9"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SCOPE = "Conditional D0 domain and original-interface semantics only; no concrete tree or full donor verdict"


def file_binding(path):
    raw = Path(path).read_bytes()
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def require_file(path, expected):
    actual = file_binding(path)
    if any(actual[k] != expected[k] for k in ("bytes", "sha256", "git_blob")):
        raise ValueError("Source binding mismatch: " + str(path))
    return actual


def inside(root, path, exists=True):
    root = Path(root).resolve()
    rel = Path(path)
    target = (root / rel).resolve()
    if rel.is_absolute() or ".." in rel.parts or not target.is_relative_to(root):
        raise ValueError("Escaping relative path: " + str(path))
    if exists and not target.is_file():
        raise ValueError("Missing input: " + str(target))
    return target


def report(roots, exact=True):
    remaining = 180000
    for root in roots:
        root = Path(root).resolve()
        if not root.exists():
            print(json.dumps({"evidence": str(root), "status": "not_created"}), flush=True)
            continue
        for path in sorted(root.rglob("*.json")):
            if path.name not in {"verdict.json", "result.json", "configuration-failure.json"}:
                continue
            try:
                data = json.loads(path.read_bytes())
            except Exception:
                continue
            compact = {k: data[k] for k in ("status", "scope", "error", "source_commit", "module")
                       if k in data}
            compact["evidence"] = str(path.relative_to(root))
            if "modules" in data:
                compact["module_states"] = {k: v.get("status") for k, v in data["modules"].items()}
            print(json.dumps(compact, sort_keys=True), flush=True)
        for path in sorted(root.rglob("commands.json")):
            try:
                commands = json.loads(path.read_bytes())
            except Exception:
                continue
            for command in commands:
                if command.get("exit_code") == 0 and not command.get("timed_out") and not command.get("launch_error"):
                    continue
                print("FAILED COMMAND " + json.dumps({k: command.get(k) for k in
                      ("label", "command", "exit_code", "timed_out", "seconds", "launch_error")}),
                      flush=True)
                for stream in ("stdout", "stderr"):
                    item = command.get(stream, {})
                    if not item.get("path") or remaining <= 0:
                        continue
                    source = inside(path.parent, item["path"])
                    raw = source.read_bytes()
                    excerpt = raw[-min(len(raw), 24000, remaining):]
                    remaining -= len(excerpt)
                    print(str(source.relative_to(root)) + " (complete bytes retained in artifact)", flush=True)
                    for line in excerpt.decode(errors="replace").splitlines():
                        print("  | " + line, flush=True)


        if not exact:
            continue
        # Exact textual receipts remain recoverable even if artifact downloads
        # are unavailable to the observing session. Never truncate these bytes.
        for path in sorted(root.rglob("*")):
            if not path.is_file():
                continue
            selected = path.name in {"verdict.json", "result.json", "commands.json",
                                     "SHA256SUMS", "configuration-failure.json"}
            if path.suffix in {".stdout", ".stderr"}:
                selected = path.stat().st_size > 0
            if not selected:
                continue
            raw = path.read_bytes()
            item = {"path": root.name + "/" + path.relative_to(root).as_posix(),
                    "bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
            try:
                item["text"] = raw.decode("utf-8")
            except UnicodeDecodeError:
                item["encoding"] = "base64"
                item["content"] = base64.b64encode(raw).decode("ascii")
            print("E128_DOMAIN_EVIDENCE " + json.dumps(item, sort_keys=True), flush=True)


def execute(args):
    repo = args.repository.resolve()
    request_raw = args.request.read_bytes()
    if not re.fullmatch(r"[0-9a-f]{64}", args.request_sha256):
        raise ValueError("Invalid expected request digest")
    if hashlib.sha256(request_raw).hexdigest() != args.request_sha256:
        raise ValueError("Frozen request digest mismatch")
    request = json.loads(request_raw)
    assert request["schema_version"] == 1 and request["kind"] == "E128_D0_DOMAIN_BRIDGE"
    assert request["status"] == "SOURCE_FROZEN_PENDING_LEAN" and request["alpha"] == "2/5"
    assert re.fullmatch(r"[0-9a-f]{40}", request["source_commit"])
    assert set(request["allowed_axioms"]) == ALLOWED
    sources = {item["path"]: item for item in request["source_files"]}
    assert len(sources) == len(request["source_files"])
    for path, item in sources.items():
        require_file(inside(repo, path), item)
    controls = {item["path"]: item for item in request["control_files"]}
    assert set(controls) == {"run_domain.py", "expected.lean"}
    assert len(controls) == len(request["control_files"])
    for path, item in controls.items():
        require_file(inside(HERE, path), item)
    common_path = PREFIX + "hosted/common.py"
    assert sources[common_path]["git_blob"] == COMMON_BLOB
    sys.path.insert(0, str(inside(repo, common_path).parent))
    from common import Recorder, binding, utc, write_json
    rec = Recorder(args.output)
    result = dict(status="running", scope=SCOPE, session_id="sess-20261214-0603-1a4f",
                  full_d0_donor_verdict=None, registered_stock_verdict=None,
                  concrete_tree_checked=False, started_at_utc=utc(),
                  request=binding(args.request), github_run=os.environ.get("GITHUB_RUN_ID"),
                  github_run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"),
                  control_commit=os.environ.get("GITHUB_SHA"))
    (rec.root / "request.json").write_bytes(request_raw)
    for path in sources:
        target = rec.root / "source-snapshot" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(inside(repo, path), target)
    for path in controls:
        target = rec.root / "control-snapshot" / path
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(inside(HERE, path), target)
    try:
        _, head, _ = rec.run("source-revision", ["git", "rev-parse", "HEAD"], cwd=repo)
        assert head.decode().strip() == request["source_commit"]
        result["source_commit"] = request["source_commit"]
        rec.run("exact-original-declarations", [sys.executable, "-I",
            inside(repo, PREFIX + "domain/extract_original.py"), "--check"], cwd=repo, timeout=120)
        if args.validate_only:
            result["status"] = "validated_only"
        else:
            if args.runtime is None:
                raise ValueError("--runtime is required for Lean verification")
            runtime = json.loads(args.runtime.read_bytes())
            pins_path = inside(repo, PREFIX + "hosted/pins.json")
            pins = json.loads(pins_path.read_bytes())
            assert request["pins"] == binding(pins_path) == runtime["pins"]
            assert runtime["status"] == "prepared" and runtime["package_revisions"] == pins["packages"]
            compiler, checker = Path(runtime["compiler"]), Path(runtime["checker"])
            require_file(compiler, runtime["binaries"]["lean"])
            require_file(checker, runtime["binaries"]["leanchecker"])
            (rec.root / "prepared-runtime.json").write_bytes(args.runtime.read_bytes())
            formal = Path(runtime["formal_directory"])
            environment = rec.root / "local-env.json"
            write_json(environment, {"compiler": str(compiler), "kernel_checker": str(checker),
                "formal_directory": str(formal), "PATH": runtime["vars"]["PATH"],
                "LEAN_PATH": runtime["vars"]["LEAN_PATH"],
                "MATHLIB_CACHE_DIR": str(formal / ".cache/mathlib")})
            guard = request["guard"]
            require_file(inside(HERE, guard["control_path"]), guard)
            destination = inside(repo, guard["source"], exists=False)
            destination.parent.mkdir(parents=True, exist_ok=True)
            guard_bytes = inside(HERE, guard["control_path"]).read_bytes()
            if destination.exists() and destination.read_bytes() != guard_bytes:
                raise ValueError("Refuse to replace an existing different literal guard")
            destination.write_bytes(guard_bytes)
            manifest = rec.root / "domain-manifest.json"
            write_json(manifest, request["numeric_manifest"])
            generic_out, domain_out = rec.root / "generic", rec.root / "domain"
            print(json.dumps({"stage_start": "generic_strict_kernel_literal_type_axioms"}), flush=True)
            rec.run("generic-strict-kernel-type-axioms", [sys.executable, "-I",
                inside(repo, PREFIX + "generic/check.py"), "--repository", repo,
                "--environment", environment, "--output", generic_out], cwd=repo, timeout=5400)
            generic = json.loads((generic_out / "verdict.json").read_bytes())
            assert generic["status"] == "passed" and generic["base_commit"] == request["source_commit"]
            print(json.dumps({"stage_start": "domain_sequential_strict_kernel_literal_types_axioms"}), flush=True)
            rec.run("domain-strict-kernel-types-axioms", [sys.executable, "-I",
                inside(repo, PREFIX + "numeric/run.py"), "--repository", repo,
                "--environment", environment, "--manifest", manifest,
                "--generic-receipt", generic_out / "verdict.json",
                "--output", domain_out, "--jobs", "1", "--timeout", "1800"],
                cwd=repo, timeout=5400)
            domain = json.loads((domain_out / "verdict.json").read_bytes())
            expected = {item["module"] for item in request["numeric_manifest"]["modules"]}
            assert domain["status"] == "passed" and set(domain["modules"]) == expected
            assert all(item["status"] == "passed" for item in domain["modules"].values())
            assert set(domain["named_axioms"]) == set(request["numeric_manifest"]["audit_names"])
            assert all(set(value) <= ALLOWED for value in domain["named_axioms"].values())
            result.update(status="passed", generic_receipt=binding(generic_out / "verdict.json"),
                          domain_receipt=binding(domain_out / "verdict.json"),
                          named_axioms=domain["named_axioms"], checked_modules=sorted(expected))
        for path, item in sources.items():
            require_file(inside(repo, path), item)
        for path, item in controls.items():
            require_file(inside(HERE, path), item)
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "verdict.json", result)
        rec.index()
        report([rec.root], exact=False)
    return 0 if result["status"] in {"passed", "validated_only"} else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path)
    parser.add_argument("--request", type=Path)
    parser.add_argument("--request-sha256")
    parser.add_argument("--runtime", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--validate-only", action="store_true")
    parser.add_argument("--report-only", nargs="+", type=Path)
    args = parser.parse_args()
    if args.report_only:
        report(args.report_only)
        return 0
    if any(x is None for x in (args.repository, args.request, args.request_sha256, args.output)):
        parser.error("--repository, --request, --request-sha256 and --output are required")
    try:
        return execute(args)
    except Exception as exc:
        failure = {"status": "configuration_failure", "scope": SCOPE,
                   "error": f"{type(exc).__name__}: {exc}",
                   "full_d0_donor_verdict": None, "registered_stock_verdict": None}
        args.output.mkdir(parents=True, exist_ok=True)
        (args.output / "configuration-failure.json").write_text(json.dumps(failure, indent=2) + "\n")
        print(json.dumps(failure), flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
