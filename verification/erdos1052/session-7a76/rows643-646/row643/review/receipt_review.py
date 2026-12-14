#!/usr/bin/env python3
"""Audit the completed canonical receipt without rerunning or changing Lean."""

from datetime import datetime, timezone
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--manifest-sha256", required=True)
parser.add_argument("--evidence", type=Path, default=ROOT / "evidence/run-001")
args = parser.parse_args()
EVIDENCE = args.evidence.resolve()
SOURCE_SHA = args.manifest_sha256
ROW = json.loads((ROOT / "review/original-input.json").read_text())["row"]["index"]
EXPECTED_RUNTIME_MANIFEST_SHA = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
RUNNER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
RUNTIME = ROOT.parent / "lean-minimal"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def load(path):
    return json.loads(path.read_text())


result = load(EVIDENCE / "result.json")
commands = load(EVIDENCE / "commands.json")
manifest = load(EVIDENCE / "source-manifest.json")
static = load(ROOT / "review/static-review.json")
require(result["status"] == "passed" and result.get("finished_utc"), "Canonical run is incomplete or failed")
require(digest(EVIDENCE / "source-manifest.json") == SOURCE_SHA == result["source_manifest_sha256"], "Source manifest changed")
require(digest(EVIDENCE / "verify.py") == RUNNER_SHA == result["runner_sha256"], "Runner changed")
require(digest(EVIDENCE / "runtime-manifest.json") == result["runtime_manifest_sha256"] == EXPECTED_RUNTIME_MANIFEST_SHA, "Runtime manifest changed")
require(manifest["source_commit"] == static["candidate_commit"], "Candidate commits differ")
require(manifest["claim_commit"] == static["claim_commit"], "Claim commits differ")
require(manifest["contract_module"] == f"review.Row{ROW}Contract", "External contract missing")
require(len(manifest["sources"]) == 26 and len(manifest["axiom_targets"]) == 43, "Module/audit coverage differs")
require(result["runtime_before"]["status"] == result["runtime_after"]["status"] == "passed", "Runtime checks failed")
require(result["stock_checker_verdict"] is None and result["upstream_publication"] is None, "Out-of-scope verdict")
require(len(commands) == result["commands_total"] == result["commands_passed"] == 55, "Incomplete command sequence")
require(all(command["status"] == "passed" and command["exit_code"] == 0 and command["failure_reason"] is None for command in commands), "Failed command present")

for item in manifest["sources"] + manifest["inputs"]:
    path = EVIDENCE / "project" / item["path"]
    data = path.read_bytes()
    require(len(data) == item["bytes"] and digest(path) == item["sha256"], "Changed source snapshot")
    require(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == item["git_blob"], "Changed source blob")
for item in static["candidate_sources"] + static["frozen_dependencies"] + static["review_sources"][:1]:
    require(any(source["path"] == item["path"] and source["sha256"] == item["sha256"] for source in manifest["sources"]), "Reviewed source omitted or changed")

strict = [str(RUNTIME / "bin/lean"), "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
checker = str(RUNTIME / "bin/leanchecker")


def stream(command, name):
    item = command[name]
    path = EVIDENCE / item["path"]
    require(path.stat().st_size == item["bytes"] and digest(path) == item["sha256"], "Changed command log")
    return path.read_text()


require(commands[0]["argv"] == [str(RUNTIME / "bin/lean"), "--version"], "Wrong version command")
require("version 4.33.1," in stream(commands[0], "stdout") and "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in stream(commands[0], "stdout"), "Wrong Lean version")
for index, source in enumerate(manifest["sources"]):
    compile_command, kernel_command = commands[1 + 2 * index:3 + 2 * index]
    module = source["module"]
    obj = source["path"][:-5] + ".olean"
    require(compile_command["label"] == "compile-" + module, "Wrong compiler command order")
    require(compile_command["argv"] == strict + ["-o", obj, source["path"]], "Non-strict compiler invocation")
    require(stream(compile_command, "stdout") == stream(compile_command, "stderr") == "", "Compilation not clean")
    require(kernel_command["label"] == "kernel-" + module and kernel_command["argv"] == [checker, "--verbose", module], "Wrong independent replay")
    require("replaying " + module in stream(kernel_command, "stdout") and stream(kernel_command, "stderr") == "", "Missing or unclean replay")
    require((EVIDENCE / "project" / obj).is_file(), "Expected object missing")

audit_compile, audit_kernel = commands[-2:]
require(audit_compile["argv"] == strict + ["-o", "VerificationAxiomAudit.olean", "VerificationAxiomAudit.lean"], "Wrong axiom-audit compile")
require(audit_kernel["argv"] == [checker, "--verbose", "VerificationAxiomAudit"], "Wrong axiom-audit replay")
require(stream(audit_compile, "stderr") == stream(audit_kernel, "stderr") == "", "Axiom audit emitted stderr")
require("replaying VerificationAxiomAudit" in stream(audit_kernel, "stdout"), "Missing axiom-audit replay")
audit_output = stream(audit_compile, "stdout")
reports = {}
pattern = re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms")
for match in pattern.finditer(audit_output):
    name = match.group(1) or match.group(3)
    require(name not in reports, "Duplicate axiom report")
    axioms = [part.strip() for part in (match.group(2) or "").split(",") if part.strip()]
    require(set(axioms).issubset(ALLOWED_AXIOMS), "Unexpected axiom")
    reports[name] = axioms
require(set(reports) == set(manifest["axiom_targets"]) and "sorryAx" not in audit_output, "Incomplete or unsound named audit")
require(reports == {entry["declaration"]: entry["axioms"] for entry in result["axiom_reports"]}, "Receipt axiom reports differ from raw output")

indexed = {}
for line in (EVIDENCE / "SHA256SUMS").read_text().splitlines():
    sha, name = line.split("  ", 1)
    require(name not in indexed, "Duplicate evidence index entry")
    indexed[name] = sha
    require(digest(EVIDENCE / name) == sha, "Evidence index mismatch")
require(set(indexed) == {str(path.relative_to(EVIDENCE)) for path in EVIDENCE.rglob("*") if path.is_file() and path.name != "SHA256SUMS"}, "Evidence index incomplete")

summary = {
    "kind": f"INDEPENDENT_ROW{ROW}_RECEIPT_REVIEW",
    "session_id": "sess-20261214-0603-7a76",
    "reviewer": "/root/lean_setup",
    "observed_utc": datetime.now(timezone.utc).isoformat(),
    "status": "PASSED",
    "scope": manifest["scope"],
    "source_commit": manifest["source_commit"],
    "source_manifest_sha256": SOURCE_SHA,
    "runner_sha256": RUNNER_SHA,
    "canonical_result_sha256": digest(EVIDENCE / "result.json"),
    "canonical_commands_sha256": digest(EVIDENCE / "commands.json"),
    "evidence_index_sha256": digest(EVIDENCE / "SHA256SUMS"),
    "evidence_files_verified": len(indexed),
    "modules_strictly_compiled_and_replayed": 26,
    "additional_axiom_audit_compiled_and_replayed": True,
    "commands_passed": 55,
    "named_axiom_reports": 43,
    "axiom_union": sorted({axiom for axioms in reports.values() for axiom in axioms}),
    "max_sampled_group_rss_bytes": max(command["peak_sampled_group_rss_bytes"] for command in commands),
    "total_command_seconds": sum(command["elapsed_seconds"] for command in commands),
    "kernel_replay_semantics": result["kernel_replay_semantics"],
    "stock_checker_verdict": None,
    "whole_h3_verdict": None,
    "upstream_publication": None,
    "note": "Independent review of frozen sources, exact commands, raw logs, named axioms, and all evidence hashes; no duplicate compiler run."
}
(ROOT / "review/receipt-review.json").write_text(json.dumps(summary, indent=2) + "\n")
print(json.dumps(summary, indent=2))
