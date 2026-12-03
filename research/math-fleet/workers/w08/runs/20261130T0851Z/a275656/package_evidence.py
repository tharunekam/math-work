"""Package exact A275656 evidence plus one truthful STATE update; no remote calls."""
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
PREFIX = WORKER + "runs/20261130T0851Z/a275656/"
W4 = "258de12509cd6d40875ab11e3db9e1d9133ddc54"
S = "664e9ad7eb46288a9344fe949067646072351a60"
E2 = "eacf6f233dead3010452e9e76acb4d8fd169000d"
REPORT_TIME = "2026-11-30T11:59:19Z"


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


request = obj("a275656_publication/REQUEST_SCHEMA_VALIDATION.json")
source_review = obj("a275656_review/REVIEW.json")
request_review = obj("a275656_review/REQUEST_BINDING.json")
adapter_review = obj("a275656_verification_review/ADAPTER_REVIEW.json")
workflow_review = obj("a275656_review/WORKFLOW_BINDING.json")
pr_description_review = obj("a275656_review/PR_DESCRIPTION_REVIEW.json")
authenticated_run = obj("a275656_publication/AUTHENTICATED_PENDING_RUN.json")
assert source_review["verdict"] == "PASS_EXACT_FINITE_SOURCE_ARITHMETIC_GUARD_AND_STATIC_LINT_EVIDENCE"
assert request_review["verdict"] == "PASS_NARROW_SOURCE_REQUEST_BINDING"
assert adapter_review["verdict"] == "PASS_NARROW_STATIC_ALLOWLIST_EXTENSION"
assert workflow_review["status"] == "WORKFLOW_PUBLICATION_BOUND_RUNTIME_PENDING"
assert pr_description_review["verdict"] == "PASS_TEMPLATE_ONLY"
assert pr_description_review["sha256"] == sha(raw("a275656_publication/PROOF_PR_BODY.template.md"))
assert authenticated_run["workflow_commit_W"] == authenticated_run["run_head"] == W4
assert authenticated_run["proof_source_commit_S"] == S
assert authenticated_run["status"] == "pending" and authenticated_run["conclusion"] is None
assert request_review["proof_source_commit_S"] == request["proof_source_commit_S"] == S
assert sha(raw("a275656_finite/proof.lean")) == "848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0"
assert sha(raw("a275656_publication/request.json")) == request["request_sha256"]
assert sha(raw("a275656_verification/verify_request.py")) == request["driver_sha256"]

observed_run = {
    "run_id": authenticated_run["run_id"], "run_attempt": authenticated_run["run_attempt"],
    "url": authenticated_run["run_url"],
    "head_sha": W4, "status": "pending", "conclusion": None,
    "observed_at": REPORT_TIME, "jobs": [],
    "observation_authority": "Controller's authenticated exact-head run observation; no author remote call.",
}
publication = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents",
    "proof_source_commit_S": S, "request_workflow_commit_W4": W4,
    "request_parent_E2": E2,
    "exact_worker_branch_readback_confirmed_by_controller": True,
    "request_git_blob": request["request_git_blob"], "request_sha256": request["request_sha256"],
    "driver_git_blob": request["driver_git_blob"], "driver_sha256": request["driver_sha256"],
    "exact_request_and_driver_readback_confirmed_by_controller": True,
    "actual_run": observed_run, "official_checker_verdict": "pending",
    "compiler_result_available": False, "no_synthetic_runtime_evidence": True,
}
save("WORKFLOW_PUBLICATION.json", publication)
state = obj("a275656_publication/STATE.requested.json")
original = deepcopy(state)
assert state["source_candidate"]["proof_source_commit"] == S
state["updated_at"] = REPORT_TIME
state["status"] = "A275656_H1_reviewed_official_run_pending_evidence_archived_A267861_pending_three_prior_results_accepted"
state["source_candidate"]["request_workflow_commit_W"] = W4
state["verification_request"]["workflow_commit_W"] = W4
state["verification_request"]["actual_run"] = observed_run
state["verification_request"]["request_in_this_checkpoint"] = False
state["verification_request"]["request_producing_commit"] = W4
state["evidence"]["full_evidence_archive"] = "included in this checkpoint at run_record"
state["run_record"] = PREFIX.rstrip("/")
state.pop("prepared_run_record_path", None)
state["previous_checkpoint"] = {"commit": W4, "path": WORKER + "STATE.json"}
state["next_action"] = "Preserve and monitor both actual pending runs. Require exact official checker, guard and axiom success and independent authenticated-artifact review before either proof is submitted; reacquire any released target before a fenced transition."
assert state["active_run"] == original["active_run"]
assert state["completed_results"] == original["completed_results"]
assert state["pending_results"] == original["pending_results"]
assert state["evidence"]["actual_lean_verdict"] == state["evidence"]["official_checker_verdict"] == "pending"
save("STATE.checkpoint.json", state)
bindings = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents",
    "operation": "append_exact_source_evidence_and_update_worker_state_after_W4",
    "expected_parent_commit": W4, "archive_prefix": PREFIX,
    "proof_source_commit_S": S, "request_workflow_commit_W4": W4,
    "actual_run": observed_run, "actual_lean_verdict": "pending",
    "driver_request_workflow_mutation_included": False,
    "only_stable_mutation": WORKER + "STATE.json",
    "proof_source_sha256": sha(raw("a275656_finite/proof.lean")),
    "request_sha256": request["request_sha256"], "driver_sha256": request["driver_sha256"],
    "unchanged_workflow_sha256": request["workflow_sha256"],
    "source_review_sha256": sha(raw("a275656_review/REVIEW.json")),
    "request_review_sha256": sha(raw("a275656_review/REQUEST_BINDING.json")),
    "adapter_review_sha256": sha(raw("a275656_verification_review/ADAPTER_REVIEW.json")),
    "workflow_binding_review_sha256": sha(raw("a275656_review/WORKFLOW_BINDING.json")),
    "pr_description_review_sha256": sha(raw("a275656_review/PR_DESCRIPTION_REVIEW.json")),
    "authenticated_pending_run_sha256": sha(raw("a275656_publication/AUTHENTICATED_PENDING_RUN.json")),
    "small_W4_package_sha256": sha(raw("a275656_publication/CONTENT_ENTRIES.json")),
    "worker_state_before_sha256": sha(raw("a275656_publication/STATE.requested.json")),
    "worker_state_after_sha256": sha(raw("a275656_evidence_publish/STATE.checkpoint.json")),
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
    ("a275656_finite", "proof/", ["proof.lean", "witnesses.json", "generate.py", "GENERATION.json", "literal_guard.lean.txt", "pinned_reduction.lean", "pinned_statement.lean", "SOURCE_IDENTITY.json", "ORDINARY_PROOF.md", "LINT.json", "LINT_BINDING.json", "run_static_lint.py"]),
    ("a275656_review", "review/", ["REVIEW.md", "REVIEW.json", "verify_candidate.py", "independent_enumeration.py", "INDEPENDENT_ENUMERATION.json", "CANDIDATE_CHECK.json", "REQUEST_BINDING.md", "REQUEST_BINDING.json", "WORKFLOW_BINDING.md", "WORKFLOW_BINDING.json", "PR_DESCRIPTION_REVIEW.md", "PR_DESCRIPTION_REVIEW.json"]),
    ("a275656_admission", "admission/", ["ADMISSION.md", "ADMISSION.json", "CLAIM_REFRESH.json", "REDUCTION.lean", "STATEMENT.lean", "COMPARISON_FILES.json", "REMOTE_OBSERVATIONS.json", "SHA256SUMS.json"]),
    ("a275656_verification", "verification/", ["verify_request.py", "verify_artifact.py", "verify_pr_artifact.py", "EXACT_DELTA.patch", "ADAPTER_BINDINGS.json", "SHA256SUMS.json", "README.md"]),
    ("a275656_verification_review", "verification/review/", ["ADAPTER_REVIEW.md", "ADAPTER_REVIEW.json"]),
    ("a275656_publication", "publication/", ["AUTHENTICATED_SOURCE_READBACK.json", "AUTHENTICATED_PENDING_RUN.json", "PROOF_SOURCE_IDENTITY.json", "REQUEST_SCHEMA_VALIDATION.json", "request.json", "prepare_request.py", "STATE.base.json", "STATE.requested.json", "PACKAGE_BINDINGS.json", "PUBLICATION_ALLOWLIST.json", "package_small_request.py", "PROOF_PR_BODY.template.md"]),
    ("a275656_evidence_publish", "", ["README.md", "WORKFLOW_PUBLICATION.json", "STATE.checkpoint.json", "PACKAGE_BINDINGS.json", "package_evidence.py"]),
]
for directory, suffix, names in groups:
    for name in names:
        add(directory + "/" + name, PREFIX + suffix + name)
add("a275656_evidence_publish/STATE.checkpoint.json", WORKER + "STATE.json")
allowlist = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents",
    "expected_parent_commit": W4, "archive_prefix": PREFIX, "files": deepcopy(records),
    "self_excluded": True, "self_path": PREFIX + "PUBLICATION_ALLOWLIST.json",
    "duplicate_paths": 0, "secret_or_temporary_url_findings": [],
    "only_stable_mutation": WORKER + "STATE.json",
    "driver_request_workflow_mutation_included": False,
}
save("PUBLICATION_ALLOWLIST.json", allowlist)
add("a275656_evidence_publish/PUBLICATION_ALLOWLIST.json", PREFIX + "PUBLICATION_ALLOWLIST.json")
content = save("CONTENT_ENTRIES.json", entries)
assembly = {
    "schema_version": 1, "expected_parent_commit": W4,
    "entry_count": len(entries), "append_only_entry_count": len(entries) - 1,
    "state_update_count": 1, "content_entries_bytes": len(content),
    "content_entries_sha256": sha(content),
    "allowlist_sha256": sha(raw("a275656_evidence_publish/PUBLICATION_ALLOWLIST.json")),
    "state_sha256": sha(raw("a275656_evidence_publish/STATE.checkpoint.json")),
    "actual_lean_verdict": "pending", "remote_mutations": False,
}
save("ASSEMBLY.json", assembly)
print(json.dumps(assembly, indent=2))
