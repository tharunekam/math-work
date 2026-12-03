"""Package exact A401368 evidence plus one truthful STATE update; no remote calls."""
from copy import deepcopy
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
import sys
from urllib.parse import parse_qsl, urlsplit

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
WORKER = "research/math-fleet/workers/w08/"
PREFIX = WORKER + "runs/20261130T0851Z/a401368/"
W5 = "bbc8e3dd6fee1943beafac7c012c5c3ab2849ab6"
S = "8f56d37fb1fc16fc2dbe2923e6219d9d353e0f51"
E3 = "8a61224012a395e2326bef7b115d1c46b409317c"
REPORT_TIME = "2026-11-30T12:16:04Z"


def raw(path):
    return (ROOT / path).read_bytes()


def obj(path):
    return json.loads(raw(path))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def save(name, value):
    data = (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()
    path = OUT / name
    if path.exists() and path.read_bytes() != data and "--refresh-unpublished" not in sys.argv:
        raise ValueError(f"refusing to replace different prepared artifact: {name}")
    path.write_bytes(data)
    return data


request = obj("a401368_publication/REQUEST_SCHEMA_VALIDATION.json")
source_review = obj("a401368_review/REVIEW.json")
request_review = obj("a401368_review/REQUEST_BINDING.json")
adapter_review = obj("a401368_verification_review/ADAPTER_REVIEW.json")
authenticated_run = obj("a401368_publication/CONTROLLER_RUN_OBSERVATION.json")
assert source_review["verdict"] == "PASS_EXACT_FINITE_SOURCE_PRIMALITY_GUARD_AND_STATIC_LINT_EVIDENCE"
assert request_review["verdict"] == "PASS_NARROW_SOURCE_REQUEST_BINDING"
assert adapter_review["verdict"] == "pass"
assert authenticated_run["workflow_commit_W"] == authenticated_run["run_head"] == W5
assert authenticated_run["proof_source_commit_S"] == S
assert authenticated_run["status"] == "completed" and authenticated_run["conclusion"] == "success"
assert request_review["proof_source_commit_S"] == request["proof_source_commit_S"] == S
assert sha(raw("a401368_finite/proof.lean")) == "c09a4265ff4ed9dc39c45f1d6574b30f527818a9354386fbe85b26e86a9fba49"
assert sha(raw("a401368_publication/request.json")) == request["request_sha256"]
assert sha(raw("a401368_verification/verify_request.py")) == request["driver_sha256"]

observed_run = {
    "run_id": authenticated_run["run_id"], "run_attempt": authenticated_run["run_attempt"],
    "job_id": authenticated_run["job_id"],
    "url": authenticated_run["run_url"],
    "head_sha": W5, "status": "completed", "conclusion": "success",
    "observed_at": REPORT_TIME, "artifact_audit_status": "pending", "independent_artifact_review": "pending",
    "observation_authority": "Controller's authenticated exact-head run observation; no author remote call.",
}
publication = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents",
    "proof_source_commit_S": S, "request_workflow_commit_W5": W5,
    "request_parent_E3": E3,
    "exact_worker_branch_readback_confirmed_by_controller": True,
    "request_git_blob": request["request_git_blob"], "request_sha256": request["request_sha256"],
    "driver_git_blob": request["driver_git_blob"], "driver_sha256": request["driver_sha256"],
    "exact_request_and_driver_readback_confirmed_by_controller": True,
    "actual_run": observed_run, "official_checker_verdict": "pending",
    "compiler_result_available": False, "no_synthetic_runtime_evidence": True,
}
save("WORKFLOW_PUBLICATION.json", publication)
state = obj("a401368_publication/STATE.requested.json")
original = deepcopy(state)
assert state["source_candidate"]["proof_source_commit"] == S
state["updated_at"] = REPORT_TIME
state["status"] = "A401368_H1_workflow_success_awaiting_artifact_audit_prior_two_controller_artifact_audits_passed_independent_reviews_pending"
state["source_candidate"]["request_workflow_commit_W"] = W5
state["verification_request"]["workflow_commit_W"] = W5
state["verification_request"]["actual_run"] = observed_run
state["verification_request"]["request_in_this_checkpoint"] = False
state["verification_request"]["request_producing_commit"] = W5
state["evidence"]["full_evidence_archive"] = "included in this checkpoint at run_record"
state["run_record"] = PREFIX.rstrip("/")
state.pop("prepared_run_record_path", None)
state["previous_checkpoint"] = {"commit": W5, "path": WORKER + "STATE.json"}
state["next_action"] = "Audit the actual A401368 success artifact and complete independent actual-artifact reviews for all three runs. Preserve exact proof/request identities; reacquire released targets before checked/publication transitions and complete their official PR acceptance gates."
earlier_audits = obj("a401368_evidence_publish/CONTROLLER_PREVIOUS_AUDITS.json")
for pending in state["pending_results"]:
    pending["runtime_evidence_stage"] = "controller_artifact_audit_passed_independent_review_pending"
    pending["evidence"]["actual_lean_verdict"] = "passed_controller_artifact_audit"
    pending["evidence"]["official_checker_verdict"] = "passed_controller_artifact_audit"
    pending["evidence"]["independent_artifact_review"] = "pending"
    pending["controller_artifact_audit"] = {
        "status": "passed", "reported_at": REPORT_TIME,
        "checks": deepcopy(earlier_audits["reported_checks"]),
        "observation_authority": earlier_audits["observation_source"],
    }
assert state["active_run"] == original["active_run"]
assert state["completed_results"] == original["completed_results"]
for current, before in zip(state["pending_results"], original["pending_results"]):
    assert current["source_candidate"] == before["source_candidate"]
    assert current["verification_request"] == before["verification_request"]
    assert current["release_record_commit"] == before["release_record_commit"]
assert state["evidence"]["actual_lean_verdict"] == state["evidence"]["official_checker_verdict"] == "pending"
save("STATE.checkpoint.json", state)
bindings = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents",
    "operation": "append_exact_source_evidence_and_update_worker_state_after_W5",
    "expected_parent_commit": W5, "archive_prefix": PREFIX,
    "proof_source_commit_S": S, "request_workflow_commit_W5": W5,
    "actual_run": observed_run, "actual_lean_verdict": "pending",
    "driver_request_workflow_mutation_included": False,
    "only_stable_mutation": WORKER + "STATE.json",
    "proof_source_sha256": sha(raw("a401368_finite/proof.lean")),
    "request_sha256": request["request_sha256"], "driver_sha256": request["driver_sha256"],
    "unchanged_workflow_sha256": request["workflow_sha256"],
    "source_review_sha256": sha(raw("a401368_review/REVIEW.json")),
    "request_review_sha256": sha(raw("a401368_review/REQUEST_BINDING.json")),
    "adapter_review_sha256": sha(raw("a401368_verification_review/ADAPTER_REVIEW.json")),
    "pr_description_template_sha256": sha(raw("a401368_publication/PROOF_PR_BODY.template.md")),
    "additional_template_peer_round": "not requested by controller",
    "authenticated_pending_run_sha256": sha(raw("a401368_publication/CONTROLLER_RUN_OBSERVATION.json")),
    "small_W5_package_sha256": sha(raw("a401368_publication/CONTENT_ENTRIES.json")),
    "worker_state_before_sha256": sha(raw("a401368_publication/STATE.requested.json")),
    "worker_state_after_sha256": sha(raw("a401368_evidence_publish/STATE.checkpoint.json")),
    "controller_confirms_unused_archive_prefix_before_publication": "required",
    "remote_actions_performed_by_packager": False,
}
save("PACKAGE_BINDINGS.json", bindings)

entries = []
records = []
seen = set()
secret = re.compile(r"(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|Bearer\s+[A-Za-z0-9._~-]{20,}|AKIA[A-Z0-9]{16}|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----)")


def add(local, remote):
    data = raw(local)
    content = data.decode("utf-8")
    assert remote not in seen
    assert remote.startswith(PREFIX) or remote == WORKER + "STATE.json"
    assert not PurePosixPath(remote).is_absolute() and ".." not in PurePosixPath(remote).parts
    assert "\x00" not in content and not secret.search(content)
    for url in re.findall(r"https?://[^\s<>\"'`]+", content):
        keys = {k.lower() for k, _ in parse_qsl(urlsplit(url.rstrip(").,;")).query)}
        assert not keys.intersection({"sig", "signature", "x-amz-signature", "x-goog-signature", "access_token", "token", "jwt"})
        assert "oaiusercontent.com" not in url
    seen.add(remote)
    entries.append({"path": remote, "mode": "100644", "type": "blob", "content": content})
    records.append({"path": remote, "local_source": local, "bytes": len(data), "sha256": sha(data), "git_blob": blob(data), "disposition": "state_update" if remote == WORKER + "STATE.json" else "append_only"})


groups = [
    ("a401368_finite", "proof/", ["proof.lean", "witnesses.json", "generate.py", "GENERATION.json", "literal_guard.lean.txt", "pinned_reduction.lean", "pinned_statement.lean", "SOURCE_IDENTITY.json", "ORDINARY_PROOF.md", "LINT.json", "LINT_BINDING.json", "run_static_lint.py"]),
    ("a401368_review", "review/", ["REVIEW.md", "REVIEW.json", "verify_candidate.py", "independent_enumeration.py", "INDEPENDENT_ENUMERATION.json", "CANDIDATE_CHECK.json", "REQUEST_BINDING.md", "REQUEST_BINDING.json"]),
    ("a401368_admission", "admission/", ["ADMISSION.md", "ADMISSION.json", "CLAIM_RECEIPT.json", "MAIN_REFRESH.json", "REDUCTION.lean", "STATEMENT.lean", "COMPARISON_SUMMARY.json", "REMOTE_OBSERVATIONS.json", "SHA256SUMS.json"]),
    ("a401368_verification", "verification/", ["verify_request.py", "verify_artifact.py", "verify_pr_artifact.py", "EXACT_DELTA.patch", "ADAPTER_BINDINGS.json", "SHA256SUMS.json", "README.md"]),
    ("a401368_verification_review", "verification/review/", ["ADAPTER_REVIEW.md", "ADAPTER_REVIEW.json"]),
    ("a401368_publication", "publication/", ["AUTHENTICATED_SOURCE_READBACK.json", "CONTROLLER_RUN_OBSERVATION.json", "PREVIOUS_WORKFLOW_SUCCESS_OBSERVATION.json", "PROOF_SOURCE_IDENTITY.json", "REQUEST_SCHEMA_VALIDATION.json", "request.json", "prepare_request.py", "STATE.base.json", "STATE.requested.json", "PACKAGE_BINDINGS.json", "PUBLICATION_ALLOWLIST.json", "package_small_request.py", "PROOF_PR_BODY.template.md"]),
    ("a401368_evidence_publish", "", ["README.md", "WORKFLOW_PUBLICATION.json", "CONTROLLER_PREVIOUS_AUDITS.json", "STATE.checkpoint.json", "PACKAGE_BINDINGS.json", "package_evidence.py"]),
]
for directory, suffix, names in groups:
    for name in names:
        add(directory + "/" + name, PREFIX + suffix + name)
add("a275656_publication/PENDING_RESEARCH_RECEIPT.json", PREFIX + "history/A275656_PENDING_RESEARCH_RECEIPT.json")
add("a401368_evidence_publish/STATE.checkpoint.json", WORKER + "STATE.json")
allowlist = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents",
    "expected_parent_commit": W5, "archive_prefix": PREFIX, "files": deepcopy(records),
    "self_excluded": True, "self_path": PREFIX + "PUBLICATION_ALLOWLIST.json",
    "duplicate_paths": 0, "secret_or_temporary_url_findings": [],
    "only_stable_mutation": WORKER + "STATE.json",
    "driver_request_workflow_mutation_included": False,
}
save("PUBLICATION_ALLOWLIST.json", allowlist)
add("a401368_evidence_publish/PUBLICATION_ALLOWLIST.json", PREFIX + "PUBLICATION_ALLOWLIST.json")
content = save("CONTENT_ENTRIES.json", entries)
assembly = {
    "schema_version": 1, "expected_parent_commit": W5,
    "entry_count": len(entries), "append_only_entry_count": len(entries) - 1,
    "state_update_count": 1, "content_entries_bytes": len(content),
    "content_entries_sha256": sha(content),
    "allowlist_sha256": sha(raw("a401368_evidence_publish/PUBLICATION_ALLOWLIST.json")),
    "state_sha256": sha(raw("a401368_evidence_publish/STATE.checkpoint.json")),
    "actual_lean_verdict": "pending", "remote_mutations": False,
}
save("ASSEMBLY.json", assembly)
print(json.dumps(assembly, indent=2))
