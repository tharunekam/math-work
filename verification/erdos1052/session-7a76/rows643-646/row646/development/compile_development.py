#!/usr/bin/env python3
"""Generate untrusted row646 data, then strictly compile every proof module.

Canonical independent kernel replay and literal-contract checks are separate.
The frozen row607 recorder only supplies process limits and raw receipts.
"""

import hashlib
import importlib.util
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
SUPPORT = ROOT.parent / "row607/harness/verify.py"
EXPECTED_SUPPORT = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
assert hashlib.sha256(SUPPORT.read_bytes()).hexdigest() == EXPECTED_SUPPORT
spec = importlib.util.spec_from_file_location("frozen_recorder_support", SUPPORT)
support = importlib.util.module_from_spec(spec)
spec.loader.exec_module(support)

OUTPUT = ROOT / "development/run-001"
assert not OUTPUT.exists(), "Development receipt must never be overwritten"
OUTPUT.mkdir(parents=True)
(OUTPUT / "tmp").mkdir()
runtime = ROOT.parent / "lean-minimal"
environment = {"PATH": str(runtime / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(ROOT),
               "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(OUTPUT / "tmp")}
recorder = support.Recorder(OUTPUT, ROOT, environment, 3500)
strict = [str(runtime / "bin/lean"), "--trust=0", "-j1", "-M3500",
          "-DElab.async=false", "-DwarningAsError=true"]
result = {"session_id": "sess-20261214-0603-7a76", "claim_commit": "519eaa088665e27a823dc4f9ac9895ecec625d18",
          "status": "RUNNING", "started_utc": support.utc_now(),
          "scope": "Development generation and strict compilation of exact original row646 only; independent kernel gate pending.",
          "recorder_source_sha256": EXPECTED_SUPPORT, "compiled_sources": []}


def compile_one(path):
    data = (ROOT / path).read_bytes()
    source_binding = {"path": path, **support.binding(data)}
    command = recorder.run("compile-" + path[:-5].replace("/", "."),
                           strict + ["-o", path[:-5] + ".olean", path], 300)
    support.require(not recorder.text(command, "stdout") and not recorder.text(command, "stderr"),
                    "Unexpected compilation diagnostics: " + path)
    support.require((ROOT / path).read_bytes() == data, "Source changed during compilation")
    source_binding["object_sha256"] = support.file_digest(ROOT / (path[:-5] + ".olean"))
    result["compiled_sources"].append(source_binding)
    support.write_json(OUTPUT / "result.json", result)


try:
    version = recorder.run("compiler-version", [str(runtime / "bin/lean"), "--version"], 30)
    result["compiler_version"] = recorder.text(version, "stdout").strip()
    support.require("version 4.33.1," in result["compiler_version"] and
                    "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in result["compiler_version"], "Wrong Lean runtime")
    for dependency in ["PureNumericDefault.lean", "lemmas/H3ResidualF2f3/Composition.lean", "lemmas/H3SegmentedF2f3/Adapter.lean"]:
        compile_one(dependency)
    generated = recorder.run("untrusted-data-generator", strict + ["--run", "GenerateRow646.lean"], 300)
    support.require(not recorder.text(generated, "stderr"), "Data generator emitted stderr")
    recorder.run("literal-module-emitter", [sys.executable, "generate_modules.py"], 30)
    manifest = json.loads((ROOT / "row646-generated-manifest.json").read_text())
    support.require(len(manifest["files"]) == 22, "Wrong candidate module count")
    result["generated_manifest_sha256"] = support.file_digest(ROOT / "row646-generated-manifest.json")
    for entry in manifest["files"]:
        support.require(support.file_digest(ROOT / entry["path"]) == entry["sha256"], "Generated source hash mismatch")
        compile_one(entry["path"])
    result["status"] = "STRICT_COMPILATION_PASSED_KERNEL_REPLAY_PENDING"
except BaseException as exc:
    result["status"] = "FAILED"
    result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
finally:
    result["finished_utc"] = support.utc_now()
    result["commands_total"] = len(recorder.commands)
    result["commands_passed"] = sum(command["status"] == "passed" for command in recorder.commands)
    support.write_json(OUTPUT / "result.json", result)
    support.write_evidence_index(OUTPUT)
    print(json.dumps({"status": result["status"], "compiled_sources": len(result["compiled_sources"]),
                      "receipt": str(OUTPUT / "result.json"), "failure": result.get("failure")}), flush=True)
sys.exit(0 if result["status"] == "STRICT_COMPILATION_PASSED_KERNEL_REPLAY_PENDING" else 1)
