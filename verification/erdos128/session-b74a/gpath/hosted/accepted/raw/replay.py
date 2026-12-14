#!/usr/bin/env python3
"""Replay the fixed GPath helper package; this is not a registered OMA submission."""
from pathlib import Path
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import time
import traceback

SESSION = "sess-20261214-0559-b74a"
EXPECTED_MANIFEST_SHA256 = "f3054bf4208fc56d31e8f63cfc7fb6f7187ae3dbeb425b53643a6f4520fd5569"
EXPECTED_SOURCE_COMMIT = "1d645b93d9061ecfe32f95f7e13b3a0501b02bda"
HERE = Path(__file__).resolve().parent
RESULTS = Path(sys.argv[1] if len(sys.argv) > 1 else "results").resolve()
RESULTS.mkdir(parents=True, exist_ok=True)
ENV = os.environ.copy()
COMMANDS = []
SUMMARY = {"session_id": SESSION, "accepted": False, "status": "RUNNING",
           "scope": "Generic helper semantics only; no concrete certificate or registered endpoint",
           "workflow_commit": ENV.get("GITHUB_SHA"), "run_id": ENV.get("GITHUB_RUN_ID"),
           "run_attempt": ENV.get("GITHUB_RUN_ATTEMPT"),
           "OMA_NO_LOCAL_CHECKS": ENV.get("OMA_NO_LOCAL_CHECKS")}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest()

def bind(path):
    data = path.read_bytes()
    return {"path": str(path), "bytes": len(data), "sha256": sha256(data), "git_blob": git_blob(data)}

def write_json(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")

def run(label, command, cwd, timeout=300):
    command = [str(x) for x in command]
    out = RESULTS / (label + ".stdout")
    err = RESULTS / (label + ".stderr")
    resource_file = RESULTS / (label + ".resource")
    wrapped = ["/usr/bin/time", "-v", "-o", str(resource_file), "--"] + command
    began = time.monotonic()
    entry = {"label": label, "command": command, "actual_wrapper": wrapped, "cwd": str(cwd),
             "started_utc": datetime.now(timezone.utc).isoformat(), "timeout_seconds": timeout}
    print(json.dumps({"start": label, "command": command}), flush=True)
    with out.open("wb") as stdout, err.open("wb") as stderr:
        process = subprocess.Popen(wrapped, cwd=cwd, env=ENV, stdout=stdout, stderr=stderr,
                                   start_new_session=True)
        timed_out = False
        try:
            code = process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            code = process.wait()
    entry.update({"exit_code": code, "timed_out": timed_out,
                  "seconds": time.monotonic() - began,
                  "stdout": bind(out), "stderr": bind(err)})
    if resource_file.exists():
        entry["resource"] = bind(resource_file)
    write_json(RESULTS / (label + ".json"), entry)
    COMMANDS.append(entry)
    write_json(RESULTS / "commands.json", COMMANDS)
    print(json.dumps({"finish": label, "exit_code": code, "seconds": entry["seconds"],
                      "timed_out": timed_out}), flush=True)
    require(code == 0 and not timed_out, "Command failed: " + label + " (see complete streams)")
    return out.read_bytes()

def fetch_commit(label, path, url, commit, partial=False):
    path.mkdir(parents=True)
    run(label + "-init", ["git", "init", "--quiet", path], path.parent)
    run(label + "-remote", ["git", "remote", "add", "origin", url], path)
    args = ["git", "-c", "protocol.version=2", "fetch", "--no-tags", "--depth=1"]
    if partial:
        args.append("--filter=blob:none")
    run(label + "-fetch", args + ["origin", commit], path, timeout=600)
    actual = run(label + "-commit", ["git", "rev-parse", "FETCH_HEAD"], path).decode().strip()
    require(actual == commit, label + " commit mismatch")

def source_from_git(repository, commit, spec, label):
    data = run(label, ["git", "show", commit + ":" + spec["repository_path"]], repository)
    require(len(data) == spec["bytes"], label + " byte count mismatch")
    require(sha256(data) == spec["sha256"], label + " SHA256 mismatch")
    require(git_blob(data) == spec["git_blob"], label + " Git blob mismatch")
    return data

def main():
    require(not ENV.get("OMA_NO_LOCAL_CHECKS"), "OMA_NO_LOCAL_CHECKS is set; replay is blocked")
    require(Path("/usr/bin/time").is_file(), "GNU time is required for resource receipts")
    manifest_path = HERE / "source-bindings.json"
    manifest_bytes = manifest_path.read_bytes()
    require(sha256(manifest_bytes) == EXPECTED_MANIFEST_SHA256, "Binding manifest checksum mismatch")
    manifest = json.loads(manifest_bytes)
    request_bytes = (HERE / "request.json").read_bytes()
    request = json.loads(request_bytes)
    require(manifest["session_id"] == SESSION and request["session_id"] == SESSION, "Session mismatch")
    require(manifest["source_commit"] == EXPECTED_SOURCE_COMMIT, "Manifest source pin mismatch")
    require(request["source_commit"] == EXPECTED_SOURCE_COMMIT, "Request source pin mismatch")
    require(request["source_bindings_sha256"] == EXPECTED_MANIFEST_SHA256, "Request manifest pin mismatch")
    require(re.fullmatch("[0-9a-f]{40}", EXPECTED_SOURCE_COMMIT) is not None, "Invalid source commit")
    require(len(manifest["sources"]) == 13, "Exactly thirteen accepted sources are required")
    (RESULTS / "source-bindings.json").write_bytes(manifest_bytes)
    (RESULTS / "request.json").write_bytes(request_bytes)
    (RESULTS / "replay.py").write_bytes(Path(__file__).read_bytes())
    SUMMARY["source_commit"] = EXPECTED_SOURCE_COMMIT
    SUMMARY["source_bindings_sha256"] = EXPECTED_MANIFEST_SHA256
    SUMMARY["platform"] = {"platform": platform.platform(), "cpu_count": os.cpu_count()}
    if Path("/proc/meminfo").exists():
        (RESULTS / "initial-meminfo").write_bytes(Path("/proc/meminfo").read_bytes())
    temporary = Path(ENV.get("RUNNER_TEMP", "/tmp"))
    run_name = "e128-gpath-b74a-" + ENV.get("GITHUB_RUN_ID", "manual") + "-" + ENV.get("GITHUB_RUN_ATTEMPT", "1")
    work = temporary / run_name
    require(not work.exists(), "Refusing to reuse a previous execution directory")
    work.mkdir(parents=True)
    SUMMARY["working_directory"] = str(work)
    write_json(RESULTS / "acceptance.json", SUMMARY)

    source_git = work / "source-git"
    fetch_commit("source", source_git, manifest["source_repository"], EXPECTED_SOURCE_COMMIT, partial=True)
    staged_sources = RESULTS / "sources"
    for index, spec in enumerate(manifest["sources"]):
        data = source_from_git(source_git, EXPECTED_SOURCE_COMMIT, spec, "source-file-%02d" % index)
        require(not re.search(rb"\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b", data),
                "Forbidden token in accepted source " + spec["local_source"])
        dest = staged_sources / spec["local_source"]
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    prior = source_from_git(source_git, EXPECTED_SOURCE_COMMIT, manifest["prior_local_replay"],
                            "prior-local-failed-replay")
    prior_json = json.loads(prior)
    require(prior_json["exit_code"] == -9 and prior_json["timed_out"] is False,
            "Prior local failure was misrepresented")
    require(prior_json["source_and_object_bindings_unchanged"] is True,
            "Prior source and object bindings changed")
    (RESULTS / "prior-local-failed-replay.json").write_bytes(prior)
    SUMMARY["prior_local_replay"] = manifest["prior_local_replay"]

    formal = work / "formal"
    fetch_commit("formal", formal, manifest["formal_conjectures_repository"],
                 manifest["formal_conjectures_commit"])
    run("formal-checkout", ["git", "checkout", "--detach", "--quiet", "FETCH_HEAD"], formal)
    require((formal / "lean-toolchain").read_text().strip() == manifest["lean_toolchain"],
            "Formal Conjectures toolchain mismatch")
    lake_manifest_before = (formal / "lake-manifest.json").read_bytes()
    packages = json.loads(lake_manifest_before)["packages"]
    mathlib = [p for p in packages if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == manifest["mathlib_commit"], "Mathlib pin mismatch")

    archive = work / "lean-4.33.1-linux.tar.zst"
    run("lean-download", ["curl", "--fail", "--location", "--silent", "--show-error", "--retry", "3",
                         "--output", archive, manifest["lean_archive_url"]], work, timeout=600)
    archive_data = archive.read_bytes()
    require(len(archive_data) == manifest["lean_archive_bytes"], "Lean archive size mismatch")
    require(sha256(archive_data) == manifest["lean_archive_sha256"], "Lean archive checksum mismatch")
    write_json(RESULTS / "lean-archive.json", bind(archive))
    del archive_data
    run("lean-extract", ["tar", "--zstd", "-xf", archive, "-C", work], work, timeout=300)
    archive.unlink()
    toolchain = work / "lean-4.33.1-linux"
    require(bind(toolchain / "bin/lean")["sha256"] == manifest["lean_executable_sha256"],
            "Lean executable checksum mismatch")
    require(bind(toolchain / "bin/leanchecker")["sha256"] == manifest["leanchecker_executable_sha256"],
            "Leanchecker executable checksum mismatch")
    ENV["PATH"] = str(toolchain / "bin") + os.pathsep + ENV["PATH"]
    ENV["MATHLIB_CACHE_DIR"] = str(work / "mathlib-cache")
    version = run("lean-version", ["lean", "--version"], formal).decode().strip()
    require(version == manifest["lean_version"], "Lean version mismatch")
    run("lake-version", ["lake", "--version"], formal)
    SUMMARY["lean_version"] = version
    SUMMARY["compiler"] = bind(toolchain / "bin/lean")
    SUMMARY["kernel_checker"] = bind(toolchain / "bin/leanchecker")

    run("narrow-cache", ["lake", "exe", "cache", "get"] + manifest["narrow_cache_targets"],
        formal, timeout=1200)
    require((formal / "lake-manifest.json").read_bytes() == lake_manifest_before,
            "Lake changed the pinned dependency manifest")
    run("tracked-toolchain-clean", ["git", "diff", "--exit-code", "--", "lean-toolchain",
                                   "lakefile.lean", "lake-manifest.json"], formal)
    package_receipts = []
    for index, package in enumerate(packages):
        require(package["type"] == "git", "Unexpected non-git dependency")
        actual = run("dependency-%02d" % index, ["git", "rev-parse", "HEAD"],
                     formal / ".lake/packages" / package["name"]).decode().strip()
        require(actual == package["rev"], "Dependency pin mismatch: " + package["name"])
        package_receipts.append({"name": package["name"], "url": package["url"], "commit": actual})
    write_json(RESULTS / "dependency-pins.json", package_receipts)

    checks = []
    axioms_all = []
    object_paths = []
    for index, spec in enumerate(manifest["sources"]):
        source = formal / spec["local_source"]
        require(not source.exists(), "Unexpected preexisting helper source")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes((staged_sources / spec["local_source"]).read_bytes())
        require(bind(source)["sha256"] == spec["sha256"], "Copied source checksum mismatch")
        relative_object = Path(".lake/build/lib/lean") / (spec["module"].replace(".", "/") + ".olean")
        native_object = formal / relative_object
        native_object.parent.mkdir(parents=True, exist_ok=True)
        require(not native_object.exists(), "Unexpected preexisting helper native object")
        label = "compile-%02d" % index
        output = run(label, ["lake", "env", "lean", "--trust=0", "-DwarningAsError=true",
                             "-o", relative_object, spec["local_source"]], formal, timeout=300)
        require((RESULTS / (label + ".stderr")).stat().st_size == 0, "Nonempty compiler stderr")
        require(native_object.is_file(), "Compiler did not emit the expected native object")
        expected = spec["expected_axiom_names"]
        parsed = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]\s*$",
                            output.decode("utf-8"), flags=re.MULTILINE)
        require(Counter(name for name, _ in parsed) == Counter(expected),
                "Axiom report names or counts differ from exact guard: " + spec["module"])
        if not expected:
            require(output == b"", "Proof module compiler output was not quiet")
        for name, values in parsed:
            ax = {value.strip() for value in values.split(",") if value.strip()}
            require(ax <= set(manifest["allowed_axioms"]), "Unapproved axiom in " + name)
            axioms_all.append({"declaration": name, "axioms": sorted(ax), "guard": spec["module"]})
        require(b"sorryAx" not in output, "sorryAx appeared in guard output")
        object_binding = bind(native_object)
        checks.append({"module": spec["module"], "source": bind(source), "native_object": object_binding,
                       "matches_local_object_reference":
                       object_binding["sha256"] == spec["local_olean_reference"]["sha256"],
                       "command_receipt": label + ".json"})
        object_paths.append(native_object)
    write_json(RESULTS / "compiled-source-object-bindings.json", checks)
    write_json(RESULTS / "axiom-audit.json", axioms_all)

    before_sources = [bind(formal / spec["local_source"]) for spec in manifest["sources"]]
    before_objects = [bind(path) for path in object_paths]
    before = {"sources": before_sources, "objects": before_objects}
    write_json(RESULTS / "fresh-bindings-before.json", before)
    try:
        run("combined-fresh", ["lake", "env", "leanchecker", "-v", "--fresh",
                               manifest["combined_module"]], formal, timeout=1500)
    finally:
        after = {"sources": [bind(formal / spec["local_source"]) for spec in manifest["sources"]],
                 "objects": [bind(path) for path in object_paths]}
        write_json(RESULTS / "fresh-bindings-after.json", after)
        SUMMARY["source_and_object_bindings_unchanged"] = before == after
    require(before == after, "Source or native object changed during fresh replay")
    SUMMARY.update({"accepted": True, "status": "STRICT_COMPILE_LITERAL_GUARDS_AXIOMS_AND_FRESH_REPLAY_PASSED",
                    "compiled_sources": len(checks), "axiom_reports": len(axioms_all),
                    "fresh_module": manifest["combined_module"], "fresh_exit_code": 0,
                    "formal_conjectures_commit": manifest["formal_conjectures_commit"],
                    "mathlib_commit": manifest["mathlib_commit"],
                    "new_first_solution": False})
    write_json(RESULTS / "acceptance.json", SUMMARY)
    print(json.dumps(SUMMARY, indent=2), flush=True)

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        SUMMARY.update({"accepted": False, "status": "FAILED", "error": str(error),
                        "error_type": type(error).__name__})
        write_json(RESULTS / "acceptance.json", SUMMARY)
        (RESULTS / "driver-error.txt").write_text(traceback.format_exc(), encoding="utf-8")
        print(json.dumps(SUMMARY, indent=2), file=sys.stderr, flush=True)
        sys.exit(1)
