"""Combine immutable evidence packages and one explicit STATE replacement locally."""
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
from urllib.parse import parse_qsl, urlsplit

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
OWNER = "tharunekam/open-math-agents"
WORKER = "research/math-fleet/workers/w08/"
RUN = WORKER + "runs/20261130T0851Z/"
META = RUN + "combined-completed-evidence/"
STATE_PATH = WORKER + "STATE.json"
PARENT = "bbc8e3dd6fee1943beafac7c012c5c3ab2849ab6"
SOURCE_PACKAGE = "a401368_evidence_publish/CONTENT_ENTRIES.json"
RUNTIME_PACKAGE = "completed_runtime_evidence_publish/CONTENT_ENTRIES.json"
SOURCE_SHA = "a1732e3f9ae33e482f7534071deacd3d0c2c474f04787c5bfdc27e453e64c810"
RUNTIME_SHA = "8042beaee62bb02a58a1e01499947d44c7f023f20360fb4bb58b88080d12a89f"
REVIEW_HASHES = {
    "a267861": "d7c0a5297c9bde98b812d22a27b0813cd514eb73dae88b0aab4b419076a2ba48",
    "a275656": "f18c8279ef5411e0546ebd5a81cf209ff84a702d00b14b1f58f8b31dd983bbb0",
    "a401368": "29bb4446af158957b4089674541e2fdaa231b7601a1ba5547a4c09baf7d8ef8f",
}
SAFE_BASE64 = {RUN + name + "/official-success/artifact.zip.base64" for name in REVIEW_HASHES}


def raw(path):
    return (ROOT / path).read_bytes()


def obj(path):
    return json.loads(raw(path))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def save(name, value):
    data = json_bytes(value)
    path = OUT / name
    if path.exists() and path.read_bytes() != data:
        raise ValueError(f"refusing to replace different prepared artifact: {name}")
    path.write_bytes(data)
    return data


source_bytes = raw(SOURCE_PACKAGE)
runtime_bytes = raw(RUNTIME_PACKAGE)
assert sha(source_bytes) == SOURCE_SHA and sha(runtime_bytes) == RUNTIME_SHA
source_entries = json.loads(source_bytes)
runtime_entries = json.loads(runtime_bytes)
assert len(source_entries) == 60 and len(runtime_entries) == 87
runtime_bindings = obj("completed_runtime_evidence_publish/PACKAGE_BINDINGS.json")
assert runtime_bindings["sha256"] == RUNTIME_SHA
receipts = runtime_bindings["targets"]
for name, expected_review_sha in REVIEW_HASHES.items():
    review_bytes = raw(name + "_review/HOSTED_INDEPENDENT_REVIEW.json")
    assert sha(review_bytes) == expected_review_sha
    review = json.loads(review_bytes)
    receipt = receipts[name]
    assert review["verdict"] in {"PASS", "PASS_ACTUAL_HOSTED_OFFICIAL_CHECKER_EVIDENCE"}
    assert not review.get("findings", []) and not review.get("material_findings", [])
    assert review["repository"] == OWNER
    for key in ("target_id", "proof_source_commit_S", "proof_sha256", "compiled_sha256"):
        assert review[key] == receipt[key]
    review_workflow = review.get("workflow_commit_W", review.get("workflow_commit_W4", review.get("workflow_commit_W5")))
    assert review_workflow == receipt["workflow_commit_W"]
    review_run = review.get("run_id", review.get("actual_run", {}).get("run_id"))
    assert review_run == receipt["run_id"]
    assert receipt["independent_review_sha256"] == expected_review_sha
    assert receipt["actual_artifact_audit"] == "PASS_ACTUAL_OFFICIAL_ARTIFACT_AUDIT"
    assert set(receipt["axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
    assert receipt["catalogue_pr_accepted"] is False and receipt["parent_conjecture_closed"] is False

original_state_entry = next(e for e in source_entries if e["path"] == STATE_PATH)
state_before = json.loads(original_state_entry["content"])
state = deepcopy(state_before)
state["updated_at"] = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
state["status"] = "three_exact_finite_H1_official_checker_and_independent_artifact_audits_passed_PR_acceptance_pending"


def mark_runtime_pass(record, name):
    receipt = receipts[name]
    evidence = record["evidence"]
    request = record["verification_request"]
    assert request["proof_source_commit_S"] == receipt["proof_source_commit_S"]
    assert request["workflow_commit_W"] == receipt["workflow_commit_W"]
    evidence["actual_lean_verdict"] = "passed"
    evidence["official_checker_verdict"] = "accepted"
    evidence["independent_artifact_review"] = "passed"
    evidence["catalogue_pr"] = None
    evidence["catalogue_pr_accepted"] = False
    evidence["merge_commit"] = None
    evidence["parent_conjecture_closed"] = False
    evidence["actual_evidence_in_this_checkpoint"] = True
    evidence["actual_verification_receipt_path"] = RUN + name + "/official-success/ACTUAL_VERIFICATION_RECEIPT.json"
    evidence["actual_artifact_sha256"] = receipt["artifact_sha256"]
    evidence["independent_review_sha256"] = receipt["independent_review_sha256"]
    record["runtime_evidence_stage"] = "official_checker_accepted_and_independent_artifact_audit_passed_PR_merge_pending"
    request["runtime_check_performed"] = True
    actual_run = request["actual_run"]
    actual_run.update({
        "run_id": receipt["run_id"], "job_id": receipt["job_id"], "run_attempt": receipt["run_attempt"],
        "head_sha": receipt["workflow_commit_W"], "status": "completed", "conclusion": "success",
        "artifact_id": receipt["artifact_id"], "artifact_sha256": receipt["artifact_sha256"],
        "artifact_audit_status": "passed", "independent_artifact_review": "passed",
    })


assert state["active_target"] == "oeis-a401368.R1.H1"
mark_runtime_pass(state, "a401368")
state["evidence"]["full_evidence_archive"] = "source and actual runtime evidence included in this checkpoint"
for record in state["pending_results"]:
    name = record["target"].split(".")[0].removeprefix("oeis-")
    assert name in {"a267861", "a275656"} and record["lease_held"] is False
    mark_runtime_pass(record, name)
state["previous_checkpoint"] = {"commit": PARENT, "path": STATE_PATH}
state["next_action"] = "Record verified stages under current fences and complete canonical proof PR acceptance and merge for all three exact leaves. Reacquire each released target before its checked/publication transition. Preserve source and request bytes and verify merged proofs before recording repository acceptance."
assert state["active_run"] == state_before["active_run"]
assert state["completed_results"] == state_before["completed_results"]
for current, before in zip(state["pending_results"], state_before["pending_results"]):
    for key in ("lease_held", "release_record_commit", "research_record_commit", "source_candidate"):
        assert current[key] == before[key]
state_raw = save("STATE.completed_checks.json", state)

entries = deepcopy(source_entries) + deepcopy(runtime_entries)
for entry in entries:
    if entry["path"] == STATE_PATH:
        entry["content"] = state_raw.decode("utf-8")
sources = {e["path"]: SOURCE_PACKAGE for e in source_entries}
sources.update({e["path"]: RUNTIME_PACKAGE for e in runtime_entries})
sources[STATE_PATH] = "combined_completed_publish/STATE.completed_checks.json"


def add(local, remote):
    data = raw(local)
    entries.append({"path": remote, "mode": "100644", "type": "blob", "content": data.decode("utf-8")})
    sources[remote] = local


for name, expected in {
    "audit_actual_runtime.py": "fd7d3a6ac98d52489d7e1915b5103e9995e904a50b23544eb49a77538f8a5f58",
    "HOSTED_INDEPENDENT_CHECK.json": "56be97ca358b460ca60db3e4de099b3faff8859c67c67c05f9750c8eaa1f9fa6",
}.items():
    local = "a267861_review/" + name
    assert sha(raw(local)) == expected
    add(local, RUN + "a267861/official-success/" + name)
add("a275656_publication/PENDING_RESEARCH_RECEIPT.json", RUN + "a275656/publication/PENDING_RESEARCH_RECEIPT.json")
for relative in ["FINDING.md", "OBSERVATIONS.json", "SHA256SUMS.json", "checkpoint/saved", "checkpoint/status.txt", "sources/backlog.yml", "sources/merger_loop.sh", "sources/merger_takeover"]:
    add("runner_blockage_audit/" + relative, RUN + "runner-blockage-audit/" + relative)
for local, remote_name in [
    ("combined_completed_publish/README.md", "README.md"),
    ("combined_completed_publish/package_combined.py", "package_combined.py"),
    ("combined_completed_publish/STATE.completed_checks.json", "STATE.completed_checks.json"),
    ("completed_runtime_evidence_publish/package_evidence.py", "package_runtime_evidence.py"),
    ("completed_runtime_evidence_publish/PACKAGE_BINDINGS.json", "RUNTIME_PACKAGE_BINDINGS.json"),
]:
    add(local, META + remote_name)
bindings = {
    "schema_version": 1, "repository": OWNER, "expected_parent_commit": PARENT,
    "operation": "one_combined_evidence_checkpoint_with_one_worker_state_update",
    "components": {
        SOURCE_PACKAGE: {"sha256": SOURCE_SHA, "entries": 60, "utf8_bytes": len(source_bytes), "unicode_characters": len(source_bytes.decode("utf-8"))},
        RUNTIME_PACKAGE: {"sha256": RUNTIME_SHA, "entries": 87, "utf8_bytes": len(runtime_bytes), "unicode_characters": len(runtime_bytes.decode("utf-8"))},
    },
    "runtime_packager_review": {
        "sha256": sha(raw("completed_runtime_evidence_publish/package_evidence.py")),
        "scope": "Inspected local read/identity-check/base64/JSON assembly; no compiler, subprocess, network or remote write.",
        "third_target_delta": "Same inspected loop extended by controller to include a401368.",
    },
    "only_replaced_input_entry": {
        "path": STATE_PATH, "before_sha256": sha(original_state_entry["content"].encode("utf-8")),
        "after_sha256": sha(state_raw), "reason": "All three authenticated official checks and independent audits passed; PR/merge acceptance remains pending.",
    },
    "source_archive_entries_preserved": 59, "runtime_entries_preserved": 87,
    "exact_verified_results": receipts, "stable_driver_request_workflow_modified": False,
    "active_lease_fields_unchanged": True, "released_lease_fields_unchanged": True,
    "previous_accepted_results_unchanged": True, "new_catalogue_PR_or_merge_acceptance_claimed": False,
    "remote_actions": False, "new_Lean_or_artifact_audit_executions": False,
}
save("PACKAGE_BINDINGS.json", bindings)
add("combined_completed_publish/PACKAGE_BINDINGS.json", META + "PACKAGE_BINDINGS.json")

by_path = {e["path"]: e for e in entries}
assert len(by_path) == len(entries)
for entry in source_entries:
    if entry["path"] != STATE_PATH:
        assert by_path[entry["path"]] == entry
for entry in runtime_entries:
    assert by_path[entry["path"]] == entry
records = []
secret = re.compile(r"(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|Bearer\s+[A-Za-z0-9._~-]{20,}|AKIA[A-Z0-9]{16}|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----)")
for entry in entries:
    assert set(entry) == {"path", "mode", "type", "content"}
    path, content = entry["path"], entry["content"]
    assert entry["mode"] == "100644" and entry["type"] == "blob"
    assert path.startswith(RUN) or path == STATE_PATH
    assert not PurePosixPath(path).is_absolute() and ".." not in PurePosixPath(path).parts
    assert "\x00" not in content and not secret.search(content), path
    assert not path.endswith(".zip")
    if path.endswith(".zip.base64"):
        assert path in SAFE_BASE64
    for url in re.findall(r"https?://[^\s<>\"'`]+", content):
        keys = {k.lower() for k, _ in parse_qsl(urlsplit(url.rstrip(").,;")).query)}
        assert not keys.intersection({"sig", "signature", "x-amz-signature", "x-goog-signature", "access_token", "token", "jwt"}), path
        assert "oaiusercontent.com" not in url, path
    data = content.encode("utf-8")
    records.append({"path": path, "local_source": sources[path], "utf8_bytes": len(data), "unicode_characters": len(content), "sha256": sha(data), "git_blob": blob(data), "disposition": "state_update" if path == STATE_PATH else "append_only"})
allowlist = {
    "schema_version": 1, "repository": OWNER, "expected_parent_commit": PARENT,
    "files": records, "self_excluded": True, "self_path": META + "PUBLICATION_ALLOWLIST.json",
    "only_stable_mutation": STATE_PATH, "duplicate_paths": 0,
    "secret_or_temporary_url_findings": [], "safe_base64_paths": sorted(SAFE_BASE64),
    "unicode_count_definition": "Number of Unicode code points in the decoded UTF-8 text, not encoded bytes.",
}
save("PUBLICATION_ALLOWLIST.json", allowlist)
add("combined_completed_publish/PUBLICATION_ALLOWLIST.json", META + "PUBLICATION_ALLOWLIST.json")
assert len(entries) == len({e["path"] for e in entries})
content = save("CONTENT_ENTRIES.json", entries)
assembly = {
    "schema_version": 1, "repository": OWNER, "expected_parent_commit": PARENT,
    "entry_count": len(entries), "append_only_entry_count": len(entries) - 1, "state_updates": 1,
    "content_entries_utf8_bytes": len(content), "content_entries_unicode_characters": len(content.decode("utf-8")),
    "content_entries_sha256": sha(content), "allowlist_sha256": sha(raw("combined_completed_publish/PUBLICATION_ALLOWLIST.json")),
    "package_bindings_sha256": sha(raw("combined_completed_publish/PACKAGE_BINDINGS.json")),
    "worker_state_sha256": sha(state_raw), "verified_targets": sorted(r["target_id"] for r in receipts.values()),
    "actual_official_checks_and_independent_reviews": "passed_all_three",
    "new_PR_or_merge_acceptance": "pending", "remote_mutations": False,
}
save("ASSEMBLY.json", assembly)
print(json.dumps(assembly, indent=2))
