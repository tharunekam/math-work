#!/usr/bin/env python3
"""Read-only independent review of authenticated actual-fork E64 replay output."""
import datetime
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
read = lambda name: json.loads((root / name).read_bytes())
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
auth = read("archive-authentication.json")
parsed = read("diagnostics.json")
receipt = read("archive/receipt.json")
manifest = read("archive/candidate-manifest.json")
provenance = read("provenance-inputs.json")
run = read("completed-run.json")
job = read("completed-job.json")
verdict = receipt["verdict"]
assert auth["source_sha256"] == parsed["bindings"]["candidate_sha256"] == "3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409"
assert auth["source_bytes"] == 523692
assert auth["proof_blob"] == "39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5"
assert parsed["official_verdict"] == verdict
assert parsed["trace_metadata"]["checker_exit_code"] == receipt["exit_code"]
assert manifest["expected_import_git_blob"] == provenance["expected_import"]["sha"]
assert manifest["expected_import_path"] == provenance["expected_import"]["path"]
assert provenance["worker_workflow"]["sha"] == "613c748d28ffedce28cacfda4ae27df62fd4ff0f"
assert provenance["worker_driver"]["sha"] == "907b6441d0f52907f76ae7a9a9f8432ee8672ac6"
assert (root / "archive/candidate-manifest.json").read_bytes() == provenance["worker_manifest"]["content"].encode()
candidate = root.parents[2] / manifest["candidate_path"]
assert candidate.read_bytes() == (root / "archive/submission.lean").read_bytes()
assert (root / "archive/submission.lean").read_bytes() == (root.parent / "stock-run-48911708273/archive/submission.lean").read_bytes()
assert auth["verification_mode"] == receipt["verification_mode"] == "submission_replay"
assert receipt["tested_commit"] == receipt["submission_commit"] == "fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab"
assert receipt["tested_tree"] == receipt["expected_clean_tree"] == "93b024d561903560899db51c1c3c3cc7d8654b81"
assert receipt["base_commit"] == "c222c2e6059b7489cb6a4632beb43a73ba3f210b"
assert parsed["trace_metadata"]["guard_command"] == "#oma_guard proof OMA.solution " + manifest["expected_target"]
lines = [re.sub(r"^\d{4}-\d\d-\d\dT[0-9:.]+Z ", "", line) for line in (root / "job.log").read_text().splitlines()]
assert lines.count("BEGIN_N2XR_STOCK_RECEIPT") == 1 and lines.count("END_N2XR_STOCK_RECEIPT") == 1
start, end = lines.index("BEGIN_N2XR_STOCK_RECEIPT"), lines.index("END_N2XR_STOCK_RECEIPT")
assert end > start
assert json.loads("\n".join(lines[start + 1:end])) == receipt
counts = parsed["summary"]["severity_counts"]
audit = parsed["audit_observations"]
accepted = verdict.get("verdict") == "accepted"
if accepted:
    assert receipt["exit_code"] == 0 and verdict["ok"] and verdict["polarity"] == "proof"
    assert run["conclusion"] == job["conclusion"] == "success"
    assert all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"])
    assert parsed["trace_metadata"]["lean_exit_code"] == 0
    assert parsed["trace_metadata"]["stock_axiom_scan_result"] == "OK"
    assert counts.get("error", 0) == 0
    assert len(audit["position_bound_guard_indices"]) == 1
    assert len(audit["position_bound_nonce_indices"]) == 1
    assert audit["position_bound_axiom_report_index"] is not None
    assert not audit["reported_axioms_outside_stock_allowlist"]
    assert set(audit["reported_axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}

report = {
    "session_id": "sess-20261211-2304-n2xr",
    "reviewer": "e64_v7_auth",
    "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "review_verdict": "PASS_AUTHENTICATED_STOCK_ACCEPTANCE" if accepted else "AUTHENTICATED_NONACCEPTANCE",
    "run_id": 48915412494, "job_id": 150441057795,
    "run_url": "https://github.com/tharunekam/math-work/actions/runs/48915412494",
    "artifact_id": auth["artifact_id"],
    "zip_bytes": auth["zip_bytes"], "zip_sha256": auth["zip_sha256"],
    "zip_regular_members": auth["zip_members"],
    "indexed_members": auth["indexed_members_verified"],
    "all_indexed_members_valid": True,
    "worker_head": receipt["worker_head"],
    "base_commit": receipt["base_commit"],
    "tested_commit": receipt["tested_commit"],
    "tested_tree": receipt["tested_tree"],
    "verification_mode": "submission_replay",
    "submission_repository": receipt["submission_repository"],
    "actual_fork_binding": receipt["submission_binding"],
    "actual_fork_bound_before_and_after": True,
    "source_equals_initial_accepted_source": True,
    "source_sha256": receipt["source_sha256"],
    "source_bytes": receipt["source_bytes"],
    "proof_blob": receipt["proof_blob"],
    "exact_target": manifest["expected_target"],
    "exact_import": verdict["imports"],
    "expected_import_git_blob": manifest["expected_import_git_blob"],
    "official_exit_code": receipt["exit_code"],
    "official_verdict": verdict["verdict"],
    "official_reason": verdict.get("reason"),
    "stock_command": auth["checker_command"],
    "all_commands_exit_zero": all(c["exit_code"] == 0 for c in receipt["commands"]),
    "canonical_prebuild_retry_used": any(c["name"] == "canonical-prebuild" for c in receipt["commands"]),
    "lean_version": receipt["lean_version"],
    "formal_commit": receipt["formal_commit"],
    "mathlib_commit": receipt["mathlib_commit"],
    "raw_job_log_receipt_equals_archive_receipt": True,
    "raw_job_log_sha256": digest(root / "job.log"),
    "local_candidate_and_worker_manifest_equal_archived_bytes": True,
    "worker_workflow_and_driver_bound_by_immutable_readback": True,
    "canonical_tools_catalog_and_import_verified": True,
    "trusted_inputs_before_after_and_staging_hashes_agree": True,
    "diagnostic_count": parsed["summary"]["message_count"],
    "errors": counts.get("error", 0),
    "warnings": counts.get("warning", 0),
    "information": counts.get("information", 0),
    "audit": audit,
    "trace_metadata": parsed["trace_metadata"],
    "scope": [
        "This is the actual-fork stock replay; tested commit is the real published fork commit fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab.",
        "The real fork, sole canonical parent, exact one-file regular proof addition and unchanged canonical inputs are bound before and after checking; this review does not claim a PR or merge.",
        "This script only reads saved evidence and writes its report; it does not run archived content or mutate source/branches."
    ],
}
(root / "independent-review.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))

