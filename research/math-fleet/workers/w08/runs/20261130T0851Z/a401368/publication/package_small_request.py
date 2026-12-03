"""Prepare exactly three local W5 entries; no remote mutation or Lean invocation."""
from copy import deepcopy
from datetime import datetime, timezone
from pathlib import Path, PurePosixPath
import hashlib
import json
import re
from urllib.parse import parse_qsl, urlsplit

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
WORKER = "research/math-fleet/workers/w08/"
E3 = "8a61224012a395e2326bef7b115d1c46b409317c"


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
    if path.exists() and path.read_bytes() != data:
        raise ValueError(f"refusing to replace different prepared artifact: {name}")
    path.write_bytes(data)
    return data


base_raw = raw("a401368_publication/STATE.base.json")
assert sha(base_raw) == "156642c7cb0ea61037fd332c328e9ca10648a858bca31a48c220cdba740eab0d"
base = json.loads(base_raw)
identity = obj("a401368_publication/PROOF_SOURCE_IDENTITY.json")
schema = obj("a401368_publication/REQUEST_SCHEMA_VALIDATION.json")
binding = obj("a401368_review/REQUEST_BINDING.json")
assert binding["verdict"] == "PASS_NARROW_SOURCE_REQUEST_BINDING" and not binding["material_findings"]
assert binding["source_identity_record_sha256"] == sha(raw("a401368_publication/PROOF_SOURCE_IDENTITY.json"))
assert binding["proof_source_commit_S"] == identity["proof_source_commit"] == schema["proof_source_commit_S"]
assert binding["request_sha256"] == schema["request_sha256"] == sha(raw("a401368_publication/request.json"))
assert schema["driver_sha256"] == sha(raw("a401368_verification/verify_request.py"))
claim = obj("a401368_admission/CLAIM_RECEIPT.json")
assert claim["commit"] == "f11f58a7612dc75af40c4b306580206aabb0c17a" and claim["revision"] == 594
assert claim["readback_confirmed"] is True
lease = claim["lease"]
assert lease["target"] == "oeis-a401368.R1.H1" and lease["target_generation"] == 1
assert lease["worker_generation"] == 5 and lease["run_id"] == base["active_run"]["run_id"]
release = obj("a275656_publication/PENDING_RESEARCH_RECEIPT.json")
assert release["evidence_commit"] == E3

observation = {
    "observed_at": "2026-11-30T12:09:49Z",
    "authority": "Controller reported authenticated exact-head workflow conclusions; author performed no remote calls.",
    "runs": [
        {"target": "oeis-a267861.R1.H1", "run_id": 46409554062, "head_sha": "95cd0a5e3a8840e811aaa9efec960f58e4f335ab", "status": "completed", "conclusion": "success"},
        {"target": "oeis-a275656.R1.H1", "run_id": 46413906451, "head_sha": "258de12509cd6d40875ab11e3db9e1d9133ddc54", "status": "completed", "conclusion": "success"},
    ],
    "stage": "workflow_success_awaiting_artifact_audit",
    "actual_checker_guard_axiom_audits": "pending",
    "repository_acceptance": "not_claimed",
}
save("PREVIOUS_WORKFLOW_SUCCESS_OBSERVATION.json", observation)
pending = deepcopy(base["pending_results"])
pending.append({
    "target": "oeis-a275656.R1.H1", "stage": "research", "lease_held": False,
    "research_record_commit": release["research_record"]["commit"],
    "release_record_commit": release["release"]["commit"], "evidence_checkpoint": E3,
    "source_candidate": deepcopy(base["source_candidate"]),
    "verification_request": deepcopy(base["verification_request"]),
    "evidence": deepcopy(base["evidence"]), "run_record": base["run_record"],
    "reacquire_before_fenced_transition": True,
})
for item in pending:
    observed = next(r for r in observation["runs"] if r["target"] == item["target"])
    previous_run = item["verification_request"]["actual_run"]
    assert previous_run["run_id"] == observed["run_id"]
    assert item["verification_request"]["workflow_commit_W"] == observed["head_sha"]
    previous_run.update({k: v for k, v in observed.items() if k != "target"})
    previous_run["observed_at"] = observation["observed_at"]
    previous_run.pop("jobs", None)
    previous_run.pop("latest_controller_report", None)
    item["runtime_evidence_stage"] = observation["stage"]
    item["evidence"]["actual_lean_verdict"] = "pending_artifact_audit"
    item["evidence"]["official_checker_verdict"] = "pending_artifact_audit"

state = deepcopy(base)
state["updated_at"] = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
state["status"] = "A401368_H1_reviewed_request_in_this_commit_A267861_and_A275656_workflow_success_awaiting_artifact_audit"
state["active_run"] = {
    "worker": "w08", "run_id": lease["run_id"], "worker_generation": 5,
    "target": lease["target"], "target_generation": 1,
    "heartbeat_at": lease["heartbeat_at"], "expires_at": lease["expires_at"],
    "control_head": claim["commit"], "control_blob": claim["blob"],
    "revision": claim["revision"], "readback_confirmed": True,
}
state["active_target"] = "oeis-a401368.R1.H1"
state["source_candidate"] = identity
state["statement_source"] = {
    "commit": "0359fcdc807047ee0eda3b5c83418506e3ac8874",
    "reduction_path": "reductions/oeis-a401368.R1.lean",
    "reduction_git_blob": "0d9621adf0f84ae72d91086216217e3cf0d8537c",
    "statement_git_blob": "73fcdaf3b712a3ff26076813124960f2dad2ca09",
    "unchanged_at_source_parent": identity["base_commit"],
}
state["evidence"] = {
    "ordinary_proof": "complete; 298 explicit natural p,q witnesses with both exact prime predicates and p+q=2*n",
    "static_official_lint": "passed",
    "independent_source_review": "passed; full source reconstruction and independent sieve/convolution certificate",
    "independent_request_binding": "passed",
    "adapter_workflow": "reviewed exact target allowlist addition; workflow unchanged",
    "actual_lean_verdict": "pending", "official_checker_verdict": "pending", "catalogue_pr": None,
    "parent_conjecture_closed": False, "novelty_claim": False,
    "prior_work_credit": "@dogaozden: reduction and recorded finite assertion; Ali Ashter: conjecture attribution in statement",
    "full_evidence_archive": "prepared locally; not included in this three-entry request commit",
}
state["verification_request"] = {
    "path": WORKER + "finite-verifier/request.json", "validated_by_frozen_original_validator": True,
    "target": "oeis-a401368.R1.H1", "proof_source_commit_S": identity["proof_source_commit"],
    "request_sha256": schema["request_sha256"], "request_git_blob": schema["request_git_blob"],
    "verification_key": schema["verification_key"], "runtime_check_performed": False,
    "workflow_commit_W": None, "actual_run": None, "request_in_this_checkpoint": True,
}
state["pending_results"] = pending
state["run_record"] = None
state["prepared_run_record_path"] = WORKER + "runs/20261130T0851Z/a401368"
state["previous_checkpoint"] = {"commit": E3, "path": WORKER + "STATE.json"}
state["next_action"] = "Read back actual W5 and observe its hosted run. Audit authenticated artifacts for the two successful earlier workflows before claiming checker/guard/axiom success or submitting a proof. Reacquire released targets before fenced transitions."
assert state["completed_results"] == base["completed_results"]
assert {r["target"] for r in pending} == {"oeis-a267861.R1.H1", "oeis-a275656.R1.H1"}
save("STATE.requested.json", state)

files = [
    ("a401368_verification/verify_request.py", WORKER + "finite-verifier/verify_request.py"),
    ("a401368_publication/request.json", WORKER + "finite-verifier/request.json"),
    ("a401368_publication/STATE.requested.json", WORKER + "STATE.json"),
]
entries = []
records = []
secret = re.compile(r"(?:gh[pousr]_[A-Za-z0-9]{20,}|github_pat_[A-Za-z0-9_]{20,}|Bearer\s+[A-Za-z0-9._~-]{20,}|AKIA[A-Z0-9]{16}|-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----)")
for local, remote in files:
    data = raw(local)
    content = data.decode("utf-8")
    assert "\x00" not in content and not secret.search(content)
    assert not PurePosixPath(remote).is_absolute() and ".." not in PurePosixPath(remote).parts
    for url in re.findall(r"https?://[^\s<>\"'`]+", content):
        keys = {k.lower() for k, _ in parse_qsl(urlsplit(url.rstrip(").,;")).query)}
        assert not keys.intersection({"sig", "signature", "x-amz-signature", "x-goog-signature", "access_token", "token", "jwt"})
    entries.append({"path": remote, "mode": "100644", "type": "blob", "content": content})
    records.append({"path": remote, "local_source": local, "bytes": len(data), "sha256": sha(data), "git_blob": blob(data)})
assert len(entries) == len({e["path"] for e in entries}) == 3
content_raw = save("CONTENT_ENTRIES.json", entries)
save("PUBLICATION_ALLOWLIST.json", {
    "schema_version": 1, "repository": "tharunekam/open-math-agents", "branch": "research/math-fleet/w08",
    "expected_parent_commit_E3": E3, "files": records, "duplicate_paths": 0,
    "secret_or_temporary_url_findings": [], "workflow_mutation_included": False, "full_archive_included": False,
})
package = {
    "schema_version": 1, "repository": "tharunekam/open-math-agents", "operation": "one_commit_three_entry_W5_request_push",
    "expected_parent_commit_E3": E3, "proof_source_commit_S": identity["proof_source_commit"],
    "request_workflow_commit_W5": None, "source_and_workflow_commits_distinct": True,
    "content_entries_sha256": sha(content_raw), "content_entries_bytes": len(content_raw),
    "base_state_sha256": sha(base_raw), "prepared_state_sha256": sha(raw("a401368_publication/STATE.requested.json")),
    "request_sha256": schema["request_sha256"], "driver_sha256": schema["driver_sha256"],
    "unchanged_workflow_sha256": schema["workflow_sha256"],
    "request_binding_review_sha256": sha(raw("a401368_review/REQUEST_BINDING.json")),
    "authenticated_source_readback_sha256": sha(raw("a401368_publication/AUTHENTICATED_SOURCE_READBACK.json")),
    "control_head": claim["commit"], "control_revision": 594,
    "prior_results": "A267861 and A275656 workflow success awaiting artifact audit; no checker acceptance claimed",
    "completed_results_preserved": True, "actual_lean_verdict": "pending", "remote_mutations": False,
}
save("PACKAGE_BINDINGS.json", package)
print(json.dumps(package, indent=2))
