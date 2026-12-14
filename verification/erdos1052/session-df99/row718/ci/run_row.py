#!/usr/bin/env python3
"""Check the exact original E1052 packet718 by bounded full-cursor proofs.

Generated cursor data and generator objects are never trusted as proof.
The unchanged released verifier rebuilds all proof modules in a separate
source-only project and independently replays every newly compiled module.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import sys
import time
import traceback

SESSION = "sess-20261214-0410-df99"
SCOPE = "h3_ordinary19961_row718_df99"
PREFIX = "verification/erdos1052/session-df99/row718"
WORKFLOW = ".github/workflows/e1052-row718-df99.yml"
CLAIM = "a2ea2ceeb20e9fa723ff287722237e1afbc03626"
VERIFIER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LIMIT = 3500
PER_COMMAND = 300
TOTAL_SECONDS = 10200

def require(ok, text):
    if not ok:
        raise RuntimeError(text)

def utc():
    return datetime.now(timezone.utc).isoformat()

def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def binding(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)

def safe(root, rel):
    value = PurePosixPath(rel)
    require(isinstance(rel, str) and rel and not value.is_absolute() and
            ".." not in value.parts and "." not in value.parts and
            str(value) == rel and "\\" not in rel, "unsafe relative path")
    path = root.joinpath(*value.parts)
    require(path.is_file() and not path.is_symlink() and
            path.resolve().is_relative_to(root), "ordinary file required: " + rel)
    return path

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args],
                                   text=True, timeout=30).strip()

def committed(root, head, rel, expected=None):
    path = safe(root, rel)
    actual = binding(path)
    fields = git(root, "ls-tree", head, "--", rel).split()
    require(fields == ["100644", "blob", actual["git_blob"], rel],
            "input is not the exact committed regular file: " + rel)
    if expected is not None:
        require(all(actual[k] == expected[k] for k in actual),
                "input pin mismatch: " + rel)
    return actual

def runtime_manifest(root):
    entries = []
    for path in sorted(root.rglob("*")):
        rel = str(path.relative_to(root))
        if path.is_symlink():
            entries.append({"path": rel, "kind": "symlink", "target": os.readlink(path)})
        elif path.is_file():
            entries.append({"path": rel, "kind": "file", "bytes": path.stat().st_size,
                            "sha256": sha(path)})
    return {"schema_version": 1, "toolchain": "leanprover/lean4:v4.33.1",
            "compiler_commit": COMPILER_COMMIT, "release_sha256": ARCHIVE_SHA,
            "release_url": RELEASE_URL, "files": entries}

def stopped(signum, frame):
    raise InterruptedError("Received signal " + str(signum))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    control = args.control.resolve(strict=True)
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    require(not (out / "controller-receipt.json").exists(), "refusing receipt overwrite")
    work = Path(os.environ["RUNNER_TEMP"]) / ("e1052-row718-df99-" + os.environ.get("GITHUB_RUN_ID", "unknown"))
    require(not work.exists(), "refusing work-directory reuse")
    work.mkdir()
    (work / "tmp").mkdir()
    start = time.monotonic()
    deadline = start + TOTAL_SECONDS
    receipt = {"schema_version": 1, "session_id": SESSION, "scope": SCOPE,
               "success": False, "started_utc": utc(), "claim_commit": CLAIM,
               "stock_checker_verdict": None, "whole_H3_proved": False,
               "registered_root_proved": False, "upstream_publication": None,
               "source_commit": None, "generated_source_status": "untrusted until verified",
               "resource_policy": {"memory_mib": LIMIT, "compile_seconds": PER_COMMAND,
                                   "kernel_seconds": PER_COMMAND, "job_seconds": TOTAL_SECONDS},
               "workflow": {key: os.environ.get(key) for key in
                            ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_REF", "GITHUB_EVENT_NAME",
                             "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_REF",
                             "GITHUB_WORKFLOW_SHA", "RUNNER_OS", "RUNNER_ARCH")}}
    child = None
    tracked = []
    try:
        save(out / "controller-receipt.json", receipt)
        require(os.environ.get("GITHUB_ACTIONS") == "true" and
                os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work" and
                os.environ.get("GITHUB_REF") == "refs/heads/swarm/problem-Erdos1052.erdos_1052" and
                os.environ.get("GITHUB_EVENT_NAME") == "push" and
                os.environ.get("RUNNER_OS") == "Linux" and os.environ.get("RUNNER_ARCH") == "X64",
                "unexpected hosted execution context")
        require(all(re.fullmatch(r"[1-9][0-9]*", os.environ.get(k, "")) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "invalid run identity")
        head = git(control, "rev-parse", "HEAD")
        require(head == os.environ.get("GITHUB_SHA"), "checkout is not actual activation")
        receipt["activation_commit"] = head
        request_rel = PREFIX + "/ci/request.json"
        request_file = safe(control, request_rel)
        require(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256) is not None and
                sha(request_file) == args.request_sha256, "wrong request bytes")
        request = json.loads(request_file.read_bytes())
        require(request["schema_version"] == 1 and request["session_id"] == SESSION and
                request["scope"] == SCOPE and request["claim_commit"] == CLAIM and
                request["row"] == 718 and request["w"] == 19961 and request["e"] == 53 and
                request["mode"] == "ordinary" and request["position"] == 645 and
                request["encoded_actions"] == 830 and request["chunk_fuel"] == 32 and
                request["max_segments"] == 64, "request scope changed")
        require(request["resource_policy"] == receipt["resource_policy"], "resource policy changed")
        inputs = request["files"]
        require(len(inputs) == 8 and len({x["path"] for x in inputs}) == 8, "exact input inventory required")
        expected_paths = {PREFIX + "/inputs/" + n for n in
                          ("PureNumericDefault.lean", "Composition.lean", "Adapter.lean", "CellOrdinary19961.lean")}
        expected_paths |= {PREFIX + "/GenerateRow718.lean", PREFIX + "/emit.py",
                           PREFIX + "/Row718Contract.lean", PREFIX + "/ci/verify.py"}
        require({x["path"] for x in inputs} == expected_paths, "unexpected input path set")
        for item in inputs:
            info = committed(control, head, item["path"], item)
            tracked.append((item["path"], info))
            target = out / "controls" / item["path"]
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(control / item["path"], target)
        for rel in (request_rel, PREFIX + "/ci/run_row.py", WORKFLOW):
            info = committed(control, head, rel)
            tracked.append((rel, info))
            target = out / "controls" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(control / rel, target)
        receipt["tracked_before"] = [{"path": p, **v} for p, v in tracked]
        verifier_file = safe(control, PREFIX + "/ci/verify.py")
        require(sha(verifier_file) == VERIFIER_SHA, "released verifier was modified")
        spec = importlib.util.spec_from_file_location("released_row_verifier", verifier_file)
        require(spec is not None and spec.loader is not None, "cannot load verifier")
        verified = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(verified)
        basic_env = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                     "TMPDIR": str(work / "tmp")}
        setup_dir = out / "setup"
        setup_dir.mkdir()
        setup = verified.Recorder(setup_dir, work, basic_env, LIMIT)
        archive = work / "lean.tar.zst"
        setup.run("download-official-runtime",
                  ["/usr/bin/curl", "--fail", "--location", "--retry", "3", "--retry-max-time", "240",
                   "--max-time", "180", "--output", str(archive), RELEASE_URL], 420)
        require(sha(archive) == ARCHIVE_SHA, "official archive digest mismatch")
        receipt["official_archive"] = {"url": RELEASE_URL, "bytes": archive.stat().st_size,
                                       "sha256": sha(archive)}
        setup.run("extract-official-runtime", ["/usr/bin/tar", "--zstd", "-xf", str(archive),
                                               "-C", str(work)], 300)
        archive.unlink()
        runtime = work / "lean-4.33.1-linux"
        runtime_data = runtime_manifest(runtime)
        runtime_file = setup_dir / "runtime-manifest.json"
        save(runtime_file, runtime_data)
        runtime_sha = sha(runtime_file)
        receipt["runtime_before_generation"] = verified.check_runtime(runtime, runtime_data)
        receipt["runtime_manifest"] = {"path": str(runtime_file.relative_to(out)), **binding(runtime_file)}
        generation_dir = out / "generation"
        generation_dir.mkdir()
        generation_project = work / "generation-project"
        generation_project.mkdir()
        for original, staged in [
                ("PureNumericDefault.lean", "PureNumericDefault.lean"),
                ("Composition.lean", "lemmas/H3ResidualF2f3/Composition.lean"),
                ("Adapter.lean", "lemmas/H3SegmentedF2f3/Adapter.lean")]:
            target = generation_project / staged
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(control / PREFIX / "inputs" / original, target)
        shutil.copyfile(control / PREFIX / "GenerateRow718.lean", generation_project / "GenerateRow718.lean")
        environment = {"PATH": str(runtime / "bin") + ":/usr/bin:/bin",
                       "LEAN_PATH": str(generation_project), "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                       "TMPDIR": str(work / "tmp")}
        generator = verified.Recorder(generation_dir, generation_project, environment, LIMIT)
        strict = [str(runtime / "bin/lean"), "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        for module in ["PureNumericDefault", "lemmas.H3ResidualF2f3.Composition",
                       "lemmas.H3SegmentedF2f3.Adapter"]:
            rel = module.replace(".", "/")
            entry = generator.run("generation-dependency-" + module,
                                  strict + ["-o", rel + ".olean", rel + ".lean"], PER_COMMAND)
            require(generator.text(entry, "stdout") == "" and generator.text(entry, "stderr") == "" and
                    (generation_project / (rel + ".olean")).is_file(),
                    "generation dependency diagnostics: " + module)
        entry = generator.run("untrusted-full-cursor-generation",
                              strict + ["--run", "GenerateRow718.lean"], PER_COMMAND)
        require(generator.text(entry, "stderr") == "", "cursor generator stderr")
        cursor_file = generation_project / "row718-cursors.json"
        require(cursor_file.is_file(), "generator produced no cursor data")
        shutil.copyfile(cursor_file, generation_dir / cursor_file.name)
        cursor = json.loads(cursor_file.read_bytes())
        require(cursor["fully_terminated"] is True and cursor["segments"] >= 1 and
                cursor["segments"] <= 64 and cursor["cursors"][-1] == [[], 0],
                "generator did not terminate at the complete empty cursor")
        receipt["untrusted_generation"] = {"cursor": binding(cursor_file),
                                           "segments": cursor["segments"],
                                           "not_proof": True}
        generated = work / "generated-sources"
        entry = generator.run("emit-literal-proof-sources",
              ["/usr/bin/python3", "-I", str(control / PREFIX / "emit.py"),
               "--cursors", str(cursor_file), "--inputs", str(control / PREFIX / "inputs"),
               "--contract", str(control / PREFIX / "Row718Contract.lean"),
               "--output", str(generated)], PER_COMMAND)
        require(generator.text(entry, "stderr") == "", "emitter stderr")
        manifest_file = generated / "source-manifest.json"
        manifest = json.loads(manifest_file.read_bytes())
        verified.validate_manifest(manifest)
        require(manifest["session_id"] == SESSION and manifest["scope"] == SCOPE and
                manifest["claim_commit"] == CLAIM and manifest["source_commit"] is None,
                "generated manifest misstates identity")
        n = cursor["segments"]
        require(len(manifest["sources"]) == n + 6 and len(manifest["axiom_targets"]) == n + 23,
                "generated proof inventory mismatch")
        receipt["generated_manifest"] = binding(manifest_file)
        receipt["expected_counts"] = {"segments": n, "modules": n + 6, "commands": 2 * n + 15,
                                      "axiom_reports": n + 23, "literal_contracts": 3}
        shutil.copytree(generated, out / "generated-sources")
        proof = out / "proof"
        argv = ["/usr/bin/python3", "-I", str(verifier_file),
                "--source-root", str(generated), "--manifest", str(manifest_file),
                "--manifest-sha256", sha(manifest_file), "--toolchain", str(runtime),
                "--runtime-manifest", str(runtime_file), "--runtime-manifest-sha256", runtime_sha,
                "--output", str(proof), "--memory-mib", "3500",
                "--compile-seconds", "300", "--kernel-seconds", "300"]
        invocation = {"argv": argv, "cwd": str(work), "environment": basic_env,
                      "started_utc": utc(), "exit_code": None, "timed_out": False}
        save(out / "verifier-execution.json", invocation)
        save(out / "controller-receipt.json", receipt)
        stdout = out / "verifier.stdout"
        stderr = out / "verifier.stderr"
        with stdout.open("wb") as so, stderr.open("wb") as se:
            child = subprocess.Popen(argv, cwd=work, env=basic_env, stdin=subprocess.DEVNULL,
                                     stdout=so, stderr=se, start_new_session=True)
            try:
                invocation["exit_code"] = child.wait(timeout=max(1, deadline - time.monotonic()))
            except subprocess.TimeoutExpired:
                invocation["timed_out"] = True
                child.terminate()
                try:
                    invocation["exit_code"] = child.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    child.kill()
                    invocation["exit_code"] = child.wait(timeout=10)
        child = None
        invocation["finished_utc"] = utc()
        invocation["stdout"] = {"path": stdout.name, **binding(stdout)}
        invocation["stderr"] = {"path": stderr.name, **binding(stderr)}
        save(out / "verifier-execution.json", invocation)
        require(invocation["exit_code"] == 0 and not invocation["timed_out"] and
                stderr.read_bytes() == b"", "actual proof verifier did not succeed")
        result = json.loads((proof / "result.json").read_bytes())
        commands = json.loads((proof / "commands.json").read_bytes())
        require(result["status"] == "passed" and result["session_id"] == SESSION and
                result["scope"] == SCOPE and result["source_commit"] is None and
                result["commands_total"] == result["commands_passed"] == 2 * n + 15 and
                len(commands) == 2 * n + 15 and
                all(x["status"] == "passed" and x["exit_code"] == 0 for x in commands) and
                len(result["axiom_reports"]) == n + 23, "actual proof receipt inventory mismatch")
        require(result["runner_sha256"] == VERIFIER_SHA and
                result["source_manifest_sha256"] == sha(manifest_file) and
                result["runtime_manifest_sha256"] == runtime_sha, "proof receipt input mismatch")
        receipt["tracked_after"] = [{"path": p, **committed(control, head, p, v)} for p, v in tracked]
        receipt["proof_result"] = {"path": "proof/result.json", **binding(proof / "result.json")}
        receipt["success"] = True
        receipt["generated_source_status"] = "strictly compiled and independently replayed; not yet committed"
    except BaseException as error:
        receipt["success"] = False
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
        (out / "controller-error.txt").write_text(traceback.format_exc(), encoding="utf-8")
    finally:
        if child is not None and child.poll() is None:
            child.terminate()
            try:
                child.wait(timeout=20)
            except subprocess.TimeoutExpired:
                child.kill()
                child.wait(timeout=10)
        # Retain actual untrusted partial data even when generation or emission failed.
        # These files never become proof acceptance merely by being preserved.
        partial = []
        if "generation_project" in locals():
            for path in sorted(generation_project.glob("row718-cursors*.json")):
                if path.is_file() and not path.is_symlink() and path.stat().st_size <= 8 * 1024 * 1024:
                    destination = out / "generation" / path.name
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(path, destination)
                    partial.append({"path": str(destination.relative_to(out)), **binding(destination)})
        if "generated" in locals() and generated.is_dir() and not (out / "generated-sources").exists():
            for path in sorted(generated.rglob("*")):
                if (path.is_file() and not path.is_symlink() and
                        path.resolve().is_relative_to(generated) and
                        path.suffix in {".lean", ".json", ".sha256"}):
                    destination = out / "generated-sources" / path.relative_to(generated)
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(path, destination)
        receipt["retained_generation_data"] = partial
        receipt["finished_utc"] = utc()
        receipt["elapsed_seconds"] = time.monotonic() - start
        save(out / "controller-receipt.json", receipt)
        print(json.dumps({"success": receipt["success"], "scope": SCOPE,
                          "receipt": str(out / "controller-receipt.json"),
                          "error": receipt.get("error")}), flush=True)
    return 0 if receipt["success"] else 1

if __name__ == "__main__":
    signal.signal(signal.SIGTERM, stopped)
    sys.exit(main())
