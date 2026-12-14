#!/usr/bin/env python3
"""Compile the narrow split repair; preserve run001 and unchanged objects."""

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
OUTPUT = ROOT / "development/run-002"
assert not OUTPUT.exists()
OUTPUT.mkdir(parents=True)
(OUTPUT / "tmp").mkdir()
runtime = ROOT.parent / "lean-minimal"
environment = {"PATH": str(runtime / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(ROOT),
               "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(OUTPUT / "tmp")}
recorder = support.Recorder(OUTPUT, ROOT, environment, 3500)
strict = [str(runtime / "bin/lean"), "--trust=0", "-j1", "-M3500",
          "-DElab.async=false", "-DwarningAsError=true"]
prior = json.loads((ROOT / "development/run-001/result.json").read_text())
assert prior["status"] == "FAILED" and len(prior["compiled_sources"]) == 21
for item in prior["compiled_sources"]:
    assert support.file_digest(ROOT / item["path"]) == item["sha256"]
    assert support.file_digest(ROOT / (item["path"][:-5] + ".olean")) == item["object_sha256"]
result = {"session_id": "sess-20261214-0603-7a76", "status": "RUNNING",
          "started_utc": support.utc_now(), "scope": "Development strict compilation of row646 split17 repair only; canonical fresh kernel gates remain separate.",
          "previous_failed_receipt_sha256": support.file_digest(ROOT / "development/run-001/result.json"),
          "reused_unchanged_strictly_compiled_sources": prior["compiled_sources"], "compiled_sources": []}

try:
    generator = recorder.run("untrusted-midpoint-generator", strict + ["--run", "GenerateMidpoint17.lean"], 300)
    support.require(not recorder.text(generator, "stderr"), "Midpoint generator emitted stderr")
    recorder.run("split17-source-emitter", [sys.executable, "split_segment17.py"], 30)
    result["revised_manifest_sha256"] = support.file_digest(ROOT / "row646-split17-manifest.json")
    for name in ["Midpoint17", "Segment17A", "Segment17B", "Segment17", "Segment18", "Segment19", "Final"]:
        path = f"lemmas/E1052Session7a76/Row646/{name}.lean"
        source = (ROOT / path).read_bytes()
        command = recorder.run("compile-" + name, strict + ["-o", path[:-5] + ".olean", path], 300)
        support.require(not recorder.text(command, "stdout") and not recorder.text(command, "stderr"), "Unexpected compiler output")
        support.require((ROOT / path).read_bytes() == source, "Source changed during compile")
        result["compiled_sources"].append({"path": path, **support.binding(source),
                                          "object_sha256": support.file_digest(ROOT / (path[:-5] + ".olean"))})
        support.write_json(OUTPUT / "result.json", result)
    result["status"] = "REVISED_STRICT_COMPILATION_PASSED_KERNEL_REPLAY_PENDING"
except BaseException as exc:
    result["status"] = "FAILED"
    result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
finally:
    result["finished_utc"] = support.utc_now()
    result["commands_total"] = len(recorder.commands)
    result["commands_passed"] = sum(command["status"] == "passed" for command in recorder.commands)
    support.write_json(OUTPUT / "result.json", result)
    support.write_evidence_index(OUTPUT)
    print(json.dumps({"status": result["status"], "new_compiled_sources": len(result["compiled_sources"]),
                      "receipt": str(OUTPUT / "result.json"), "failure": result.get("failure")}), flush=True)
sys.exit(0 if result["status"] == "REVISED_STRICT_COMPILATION_PASSED_KERNEL_REPLAY_PENDING" else 1)
