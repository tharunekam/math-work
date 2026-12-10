#!/usr/bin/env python3
"""Measure one isolated E107 case using the frozen Init-only projection.

No canonical target is asserted. Only ExactCore and a fresh length-one window
are compiled. The archived runner supplies audited process/logging primitives;
its run() and main() functions are never invoked.
"""
from __future__ import annotations
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import tarfile

PREFIX = "verification/e107-reduced-9538/session-92ea"
ARCHIVE_RELATIVE = PREFIX + "/native/projection-v2.tar.gz"
ARCHIVE_BYTES = 453447
ARCHIVE_SHA256 = "388364cd52fbc436fc59585ac662a1d40cd5d01b8bcf63c51024713d86221b7a"
CORE_SHA256 = "ce625e61d87e9a9a12a8d2ec72b9b25a42de23d3872f47bba23492b67ac1ea16"
BINDING_SHA256 = "01821adfc7b75496cf25e0967f1034ba12898284125ee39cb8bc8aedf6743f44"
PRIMITIVES_SHA256 = "1b3a684941eaddab5ac14d4fa5f3a66620b3985b383adf00ec3f6a7b47f485b4"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
BINARY_SHA256 = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}
MEMBERS = {
    "core-input/ExactCore.lean": (244183, CORE_SHA256),
    "core-input/source-binding.json": (20814, BINDING_SHA256),
    "native-harness/verify_exact_core.py": (16841, PRIMITIVES_SHA256),
}
SCOPE = "isolated_original_predicate_case_0_only_not_canonical_acceptance"
PROBE_MODULE = "WindowProbe0_1"
PROBE_THEOREM = "caseZero"
PROBE_SOURCE = """import ExactCore

open E107ExactAccess

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem caseZero : E107Window e107DispatchCase 0 1 := by decide +kernel

#print axioms caseZero
"""


def sha(data):
    return hashlib.sha256(data).hexdigest()


def digest(path):
    result = hashlib.sha256()
    with Path(path).open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def record(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def stamp():
    return datetime.now(timezone.utc).isoformat()


def prepare(checkout, results):
    archive_path = checkout / ARCHIVE_RELATIVE
    require(archive_path.stat().st_size == ARCHIVE_BYTES, "Projection archive size differs")
    require(digest(archive_path) == ARCHIVE_SHA256, "Projection archive digest differs")
    sources = results / "sources"
    sources.mkdir(exist_ok=True)
    extracted = {}
    with tarfile.open(archive_path, "r:gz") as archive:
        for member_name, (size, expected) in MEMBERS.items():
            matches = [item for item in archive.getmembers()
                       if item.name == member_name and item.isfile()]
            require(len(matches) == 1, "Expected one archive member: " + member_name)
            item = matches[0]
            require(item.size == size, "Archive member size differs: " + member_name)
            data = archive.extractfile(item).read()
            require(len(data) == size and sha(data) == expected,
                    "Archive member digest differs: " + member_name)
            destination = sources / member_name
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(data)
            extracted[member_name] = destination
    binding = json.loads(extracted["core-input/source-binding.json"].read_text())
    require(binding["files"]["ExactCore.lean"]["sha256"] == CORE_SHA256 and
            binding["files"]["ExactCore.lean"]["bytes"] == 244183,
            "Manifest does not identify the pinned core")
    core_source = extracted["core-input/ExactCore.lean"].read_text()
    require(re.findall(r"^import (.+)$", core_source, re.M) == ["Init"],
            "Core is not the frozen Init-only closure")
    build = results / "build"
    require(not build.exists() or not any(build.iterdir()), "Diagnostic build directory must be empty")
    build.mkdir(exist_ok=True)
    shutil.copyfile(extracted["core-input/ExactCore.lean"], build / "ExactCore.lean")
    probe = PROBE_SOURCE.encode()
    (sources / (PROBE_MODULE + ".lean")).write_bytes(probe)
    (build / (PROBE_MODULE + ".lean")).write_bytes(probe)
    shutil.copyfile(Path(__file__), sources / "native-singleton.py")
    workflow = checkout / ".github/workflows/e107-singleton-92ea.yml"
    if workflow.is_file():
        shutil.copyfile(workflow, sources / workflow.name)
    primitives = runpy.run_path(str(extracted["native-harness/verify_exact_core.py"]),
                               run_name="e107_singleton_logging_primitives")
    required = ("command", "succeeded", "axioms", "artifacts")
    require(all(callable(primitives.get(name)) for name in required),
            "Archived logging primitives are incomplete")
    return build, primitives, {
        "projection_archive": {"path": ARCHIVE_RELATIVE, "bytes": ARCHIVE_BYTES,
                               "sha256": ARCHIVE_SHA256},
        "archive_members": {name: {"bytes": value[0], "sha256": value[1]}
                            for name, value in MEMBERS.items()},
        "sources": {"ExactCore.lean": CORE_SHA256, PROBE_MODULE + ".lean": sha(probe)},
        "generated_probe_bytes": len(probe),
        "logging_primitives_run_invoked": False,
        "original_source_sha256": binding["source"]["sha256"],
    }


def verify(args, summary):
    checkout, results, toolchain = args.checkout.resolve(), args.results.resolve(), args.toolchain.resolve()
    build, primitives, inputs = prepare(checkout, results)
    summary["inputs"] = inputs
    binaries = {}
    for name, expected in BINARY_SHA256.items():
        binary = toolchain / "bin" / name
        require(digest(binary) == expected, "Unexpected official binary: " + name)
        binaries[name] = binary
    environment = dict(os.environ)
    environment["LEAN_SYSROOT"] = str(toolchain)
    environment["LEAN_PATH"] = str(build)
    environment["LEAN_NUM_THREADS"] = "1"
    environment["PATH"] = str(toolchain / "bin") + os.pathsep + environment.get("PATH", "")
    environment["LD_LIBRARY_PATH"] = os.pathsep.join(
        [str(toolchain / "lib/lean"), str(toolchain / "lib"),
         environment.get("LD_LIBRARY_PATH", "")])
    summary["toolchain"] = {
        "root": str(toolchain), "binary_sha256": BINARY_SHA256,
        "release_sha256_verified_by_workflow": RELEASE_SHA256,
        "expected_commit": LEAN_COMMIT,
    }
    record(results / "summary.json", summary)

    def phase(module, kind, argv, timeout=1800):
        print(json.dumps({"event": "phase-started", "module": module, "phase": kind}), flush=True)
        result = primitives["command"](argv, build, environment,
                                       results / "commands" / module, kind, timeout)
        summary["commands"].append({"module": module, "phase": kind, **result})
        record(results / "summary.json", summary)
        print(json.dumps({"event": "phase-finished", "module": module, "phase": kind,
                          "exit_code": result["exit_code"], "timed_out": result["timed_out"],
                          "wall_seconds": result["wall_seconds"],
                          "peak_rss_kib": result["peak_rss_kib"]}), flush=True)
        require(primitives["succeeded"](result), module + " " + kind + " failed; see raw log")
        return result

    version_result = phase("Toolchain", "version", [str(binaries["lean"]), "--version"], 60)
    version = Path(version_result["log"]).read_text(errors="replace").strip()
    require(re.search(r"\bversion 4\.33\.1\b", version) is not None and LEAN_COMMIT in version,
            "Lean version or commit differs")
    summary["toolchain"]["version"] = version
    core_objects = None
    flags = ["-j1", "-s65536", "-M6000", "-DElab.async=false",
             "-DautoImplicit=false", "-DwarningAsError=true"]
    for module in ("ExactCore", PROBE_MODULE):
        source_path = build / (module + ".lean")
        source_hash = inputs["sources"][source_path.name]
        require(digest(source_path) == source_hash, "Source changed before compiler")
        if core_objects is not None:
            require(primitives["artifacts"](build, "ExactCore") == core_objects,
                    "Core object dependency changed")
        compiled = phase(module, "compile",
                         [str(binaries["lean"]), *flags, "-o", module + ".olean", module + ".lean"])
        require(digest(source_path) == source_hash, "Source changed during compiler")
        before_kernel = primitives["artifacts"](build, module)
        require(module + ".olean" in before_kernel, "Compiler produced no expected object")
        parsed_axioms = None
        if module == PROBE_MODULE:
            parsed_axioms = primitives["axioms"](Path(compiled["log"]), PROBE_THEOREM)
        phase(module, "kernel", [str(binaries["leanchecker"]), "-v", module])
        require(digest(source_path) == source_hash, "Source changed during kernel replay")
        require(primitives["artifacts"](build, module) == before_kernel,
                "Object changed during kernel replay")
        for name, expected in BINARY_SHA256.items():
            require(digest(binaries[name]) == expected, "Binary changed during verification")
        if core_objects is not None:
            require(primitives["artifacts"](build, "ExactCore") == core_objects,
                    "Core dependency changed during singleton verification")
            require(digest(build / "ExactCore.lean") == CORE_SHA256,
                    "Core source changed during singleton verification")
        accepted = {
            "scope": SCOPE, "canonical_acceptance": False, "module": module,
            "source_sha256": source_hash, "objects": before_kernel,
            "version": version, "binary_sha256": BINARY_SHA256,
        }
        if module == "ExactCore":
            core_objects = before_kernel
            accepted.update({"result": "core_compiler_and_independent_kernel_passed",
                             "finite_cases_proved": 0, "axiom_audit": "no_case_theorem_in_core"})
        else:
            accepted.update({"result": "isolated_case_0_compiler_and_independent_kernel_passed",
                             "theorem": PROBE_THEOREM,
                             "statement": "E107Window e107DispatchCase 0 1",
                             "half_open_range": [0, 1], "finite_cases_proved": 1,
                             "axioms": parsed_axioms, "source_to_core": core_objects})
        summary["verified_modules"].append(accepted)
        record(results / (module + ".verified.json"), accepted)
        record(results / "summary.json", summary)
        print(json.dumps({"event": "verified-isolated-module", **accepted}), flush=True)
    summary["status"] = "isolated_exact_case_0_verified"
    summary["finite_cases_proved"] = 1
    summary["theorem"] = PROBE_THEOREM


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, default=Path.cwd())
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--results", type=Path, default=Path("results"))
    args = parser.parse_args()
    args.results = args.results.resolve()
    args.results.mkdir(parents=True, exist_ok=True)
    summary = {
        "scope": SCOPE, "canonical_acceptance": False, "finite_cases_proved": 0,
        "status": "started", "started_utc": stamp(), "commands": [], "verified_modules": [],
        "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "diagnostic_script_sha256": digest(Path(__file__)),
        "per_proof_phase_timeout_seconds": 1800, "compiler_memory_limit_mb": 6000,
        "rss_note": "Linux wait4 per-command process RSS; not total hosted-job memory.",
    }
    record(args.results / "summary.json", summary)
    code = 0
    try:
        verify(args, summary)
    except BaseException as error:
        code = 1
        summary["status"] = "failed_stopped_without_claiming_case_success"
        summary["error"] = type(error).__name__ + ": " + str(error)
        print(json.dumps({"event": "diagnostic-failed", "canonical_acceptance": False,
                          "error": summary["error"]}), flush=True)
    summary["finished_utc"] = stamp()
    record(args.results / "summary.json", summary)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
