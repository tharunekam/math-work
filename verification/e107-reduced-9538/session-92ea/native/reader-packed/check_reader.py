#!/usr/bin/env python3
"""Check the original one-step reader transport and two closed packed-reader tests."""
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

SCOPE = "source_bound_original_reader_conditional_on_packed_equality"
MODULE = "ReaderGeneral"
NAMES = [
    "readClause_push_last", "traceChecks_singleton", "withParents_reader",
    "traceChecks_singleton_reader", "cached_zero_accepts", "complete_zero_of_agreement",
    "caseDB_packed_reader", "zero_packed_values", "zero_agreement_of_packed",
    "dispatch_zero_of_packed", "readerOne_sound", "caseDB_more", "readerSplit_sound",
    "readerCases_sound", "readerFirst", "original_samples_of_packed",
]
BASE_SHA256 = "e5d17f5b5c7b7887df57ecfe6d8ad021d5b71816e24217108fb5f31dd5e241f2"
SUFFIX_GIT_ID = "5d8bac8c5272b5532f33b8a59e396d4eac460d91"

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



def verify(toolchain, results, summary):
    root = Path.cwd()
    source_dir = root / PREFIX / "native" / "reader-packed"
    base = (source_dir / "ExactReaderPacked.lean").read_bytes()
    suffix = (source_dir / "general.lean.inc").read_bytes()
    require(sha(base) == BASE_SHA256, "Verified base module hash differs")
    require(hashlib.sha1(b"blob " + str(len(suffix)).encode() + b"\0" + suffix).hexdigest()
            == SUFFIX_GIT_ID, "Reader proof suffix differs")
    archive = root / ARCHIVE_RELATIVE
    require(archive.stat().st_size == ARCHIVE_BYTES and digest(archive) == ARCHIVE_SHA256,
            "Projection archive differs")
    with tarfile.open(archive, "r:gz") as tar:
        helper = tar.extractfile("native-harness/verify_exact_core.py").read()
        require(sha(helper) == PRIMITIVES_SHA256, "Logging primitives differ")
        core = tar.extractfile("core-input/ExactCore.lean").read()
        require(sha(core) == CORE_SHA256 and base.startswith(core), "Exact core prefix differs")
    build = results / "build"
    build.mkdir()
    helper_path = results / "primitives.py"
    helper_path.write_bytes(helper)
    tools = runpy.run_path(str(helper_path), run_name="reader_logging_only")
    source = build / (MODULE + ".lean")
    source.write_bytes(base + suffix)
    shutil.copyfile(Path(__file__), results / "check_reader.py")
    shutil.copyfile(source_dir / "general.lean.inc", results / "general.lean.inc")
    summary.update({"source_sha256": digest(source), "source_bytes": source.stat().st_size,
                    "base_sha256": BASE_SHA256, "suffix_git_id": SUFFIX_GIT_ID,
                    "suffix_sha256": sha(suffix), "core_sha256": CORE_SHA256,
                    "driver_sha256": digest(Path(__file__)), "binary_sha256": BINARY_SHA256,
                    "release_sha256_checked_by_workflow": RELEASE_SHA256})
    record(results / "summary.json", summary)
    env = dict(os.environ, LEAN_SYSROOT=str(toolchain), LEAN_PATH=str(build),
               LEAN_NUM_THREADS="1", PATH=str(toolchain / "bin")+os.pathsep+os.environ["PATH"],
               LD_LIBRARY_PATH=os.pathsep.join([str(toolchain / "lib/lean"), str(toolchain / "lib")]))
    binaries = {n: toolchain / "bin" / n for n in BINARY_SHA256}
    def identity():
        require(all(digest(binaries[k]) == v for k, v in BINARY_SHA256.items()), "Binary differs")
        require(digest(source) == summary["source_sha256"], "Reader source changed")
    def phase(name, command, timeout):
        identity()
        result = tools["command"](command, build, env, results / "commands", name, timeout)
        summary["phases"][name] = result
        record(results / "summary.json", summary)
        print(json.dumps({"event": "phase", "name": name, **result}), flush=True)
        log = Path(result["log"])
        if not tools["succeeded"](result):
            print(log.read_text(errors="replace")[-6000:], flush=True)
            raise RuntimeError(name + " did not succeed")
        identity()
        return log
    version = phase("version", [str(binaries["lean"]), "--version"], 60).read_text().strip()
    require("version 4.33.1," in version and LEAN_COMMIT in version, "Wrong Lean build")
    summary["version"] = version
    log = phase("compile", [str(binaries["lean"]), "-j1", "-s65536", "-M5500",
                "-DElab.async=false", "-DautoImplicit=false", "-DwarningAsError=true",
                "-o", MODULE + ".olean", MODULE + ".lean"], 1100)
    prefix = "_private." + MODULE + ".0.OMA.E107CompactProof."
    axioms = {n: tools["axioms"](log, prefix + n) for n in NAMES}
    summary["axioms"] = axioms
    objects = tools["artifacts"](build, MODULE)
    require(MODULE + ".olean" in objects, "Compiler object missing")
    phase("kernel", [str(binaries["leanchecker"]), "-v", MODULE], 1100)
    require(objects == tools["artifacts"](build, MODULE), "Kernel object changed")
    summary["objects"] = objects
    summary["status"] = "verified_conditional_reader"
    summary["packed_reader_indices"] = [0, 5]
    print(json.dumps({"event": "conditional-reader-verified", **summary}), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    args = parser.parse_args()
    output = args.results.resolve()
    output.mkdir(exist_ok=True, parents=True)
    summary = {"scope": SCOPE, "canonical_acceptance": False,
               "unconditional_original_cases": 0, "status": "started", "phases": {},
               "github_sha": os.getenv("GITHUB_SHA"), "run": os.getenv("GITHUB_RUN_ID"),
               "attempt": os.getenv("GITHUB_RUN_ATTEMPT"), "started": stamp()}
    code = 0
    try:
        verify(args.toolchain.resolve(), output, summary)
    except BaseException as exc:
        summary.update({"status": "failed", "error": type(exc).__name__ + ": " + str(exc)})
        print(json.dumps({"event": "reader-failed", "error": summary["error"]}), flush=True)
        code = 1
    summary["finished"] = stamp()
    record(output / "summary.json", summary)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
