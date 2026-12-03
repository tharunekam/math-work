"""Assemble exactly three local W4 entries, with no remote calls or runtime work."""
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
E2 = "eacf6f233dead3010452e9e76acb4d8fd169000d"
CONTROL = "bfbffb85e9cf79268d62fcae08c5fea2ada654ee"
RELEASE = "59dd54217d9e12a1416234943c784ba3842f5ada"
RESEARCH = "8931b71336c881947d9489552921edcae0c363d2"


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


base_raw = raw("a275656_publication/STATE.base.json")
assert sha(base_raw) == "08b4468e9496659100506d9b24ec4ac325955f152e09ca74b9854736bfd823f7"
base = json.loads(base_raw)
identity = obj("a275656_publication/PROOF_SOURCE_IDENTITY.json")
schema = obj("a275656_publication/REQUEST_SCHEMA_VALIDATION.json")
binding = obj("a275656_review/REQUEST_BINDING.json")
assert binding["verdict"] == "PASS_NARROW_SOURCE_REQUEST_BINDING" and not binding["material_findings"]
assert binding["source_identity_record_sha256"] == sha(raw("a275656_publication/PROOF_SOURCE_IDENTITY.json"))
assert binding["proof_source_commit_S"] == identity["proof_source_commit"] == schema["proof_source_commit_S"]
assert binding["request_sha256"] == schema["request_sha256"] == sha(raw("a275656_publication/request.json"))
assert schema["driver_sha256"] == sha(raw("a275656_verification/verify_request.py"))
heartbeat = obj("next_worker_coordination/a275_heartbeat1/proposal.json")
assert heartbeat["confirmation"]["state_revision"] == 588
assert heartbeat["confirmation"]["control_blob_sha"] == "809184633d2d2f5f47c80773641eba148b69505a"
lease = heartbeat["result"]["target"]["lease"]
assert lease["target"] == "oeis-a275656.R1.H1" and lease["target_generation"] == 1
assert lease["worker_generation"] == 5 and lease["run_id"] == base["active_run"]["run_id"]

state = deepcopy(base)
state["updated_at"] = datetime.now(timezone.utc).isoformat().replace("+00:00", "Z")
state["status"] = "A275656_H1_reviewed_official_check_request_in_this_commit_A267861_pending_three_prior_results_accepted"
state["active_run"] = {
    "worker": "w08", "run_id": lease["run_id"], "worker_generation": 5,
    "target": "oeis-a275656.R1.H1", "target_generation": 1,
    "heartbeat_at": lease["heartbeat_at"], "expires_at": lease["expires_at"],
    "control_head": CONTROL, "control_blob": heartbeat["confirmation"]["control_blob_sha"],
    "revision": 588, "readback_confirmed": True,
}
state["active_target"] = "oeis-a275656.R1.H1"
state["source_candidate"] = identity
state["statement_source"] = {
    "commit": "0359fcdc807047ee0eda3b5c83418506e3ac8874",
    "reduction_path": "reductions/oeis-a275656.R1.lean",
    "reduction_git_blob": "09b71544e25514078575e140b5f17aac66acd2fd",
    "statement_git_blob": "442aa152831527e61c04486d538399adb43536d7",
}
state["evidence"] = {
    "ordinary_proof": "complete; 200 explicit natural witnesses with x <= y <= z and exact power-of-four identity",
    "static_official_lint": "passed",
    "independent_source_review": "passed; complete source reconstruction and independent inverse-residual enumeration",
    "independent_request_binding": "passed",
    "adapter_workflow": "reviewed exact target allowlist addition; workflow unchanged",
    "actual_lean_verdict": "pending", "official_checker_verdict": "pending",
    "catalogue_pr": None, "parent_conjecture_closed": False, "novelty_claim": False,
    "prior_work_credit": "@dogaozden: existing reduction and recorded finite assertion",
    "full_evidence_archive": "prepared locally; not included in this three-entry request commit",
}
state["verification_request"] = {
    "path": WORKER + "finite-verifier/request.json",
    "validated_by_frozen_original_validator": True,
    "target": "oeis-a275656.R1.H1", "proof_source_commit_S": identity["proof_source_commit"],
    "request_sha256": schema["request_sha256"], "request_git_blob": schema["request_git_blob"],
    "verification_key": schema["verification_key"],
    "runtime_check_performed": False, "workflow_commit_W": None, "actual_run": None,
    "request_in_this_checkpoint": True,
}
old_request = deepcopy(base["verification_request"])
old_observation = obj("next_worker_coordination/a267_pending_record/proposal.json")["action"]["evidence"]["verification_request"]
old_request["actual_run"] = {
    "run_id": old_observation["run_id"], "job_id": old_observation["job_id"],
    "run_attempt": old_observation["run_attempt"], "url": old_observation["run_url"],
    "status": old_observation["status"], "conclusion": old_observation["conclusion"],
    "observed_at": old_observation["observed_at"],
    "latest_controller_report": "Still queued with steps=[] and no assigned runner when W4 was prepared.",
}
state["pending_results"] = deepcopy(base["pending_results"]) + [{
    "target": "oeis-a267861.R1.H1", "stage": "research", "lease_held": False,
    "research_record_commit": RESEARCH, "release_record_commit": RELEASE,
    "evidence_checkpoint": E2, "source_candidate": deepcopy(base["source_candidate"]),
    "verification_request": old_request, "evidence": deepcopy(base["evidence"]),
    "run_record": base["run_record"], "reacquire_before_fenced_transition": True,
}]
state["run_record"] = None
state["prepared_run_record_path"] = WORKER + "runs/20261130T0851Z/a275656"
state["previous_checkpoint"] = {"commit": E2, "path": WORKER + "STATE.json"}
state["next_action"] = "Read back actual request workflow commit W4 and observe its real hosted run. Preserve and audit A267861's existing queued run. Require exact official checker, guard and axiom success before either proof is submitted; reacquire any released target before a fenced transition."
assert state["completed_results"] == base["completed_results"]
assert state["active_run"]["worker_generation"] == base["active_run"]["worker_generation"]
save("STATE.requested.json", state)

files = [
    ("a275656_verification/verify_request.py", WORKER + "finite-verifier/verify_request.py"),
    ("a275656_publication/request.json", WORKER + "finite-verifier/request.json"),
    ("a275656_publication/STATE.requested.json", WORKER + "STATE.json"),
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
allowlist = {
    "schema_version": 1, "repository": OWNER, "branch": "research/math-fleet/w08",
    "expected_parent_commit_E2": E2, "files": records,
    "duplicate_paths": 0, "secret_or_temporary_url_findings": [],
    "workflow_mutation_included": False, "full_archive_included": False,
}
save("PUBLICATION_ALLOWLIST.json", allowlist)
package = {
    "schema_version": 1, "repository": OWNER, "operation": "one_commit_three_entry_W4_request_push",
    "expected_parent_commit_E2": E2, "proof_source_commit_S": identity["proof_source_commit"],
    "request_workflow_commit_W4": None, "source_and_workflow_commits_distinct": True,
    "content_entries_sha256": sha(content_raw), "content_entries_bytes": len(content_raw),
    "base_state_sha256": sha(base_raw), "prepared_state_sha256": sha(raw("a275656_publication/STATE.requested.json")),
    "request_sha256": schema["request_sha256"], "driver_sha256": schema["driver_sha256"],
    "unchanged_workflow_sha256": schema["workflow_sha256"],
    "request_binding_review_sha256": sha(raw("a275656_review/REQUEST_BINDING.json")),
    "authenticated_source_readback_sha256": sha(raw("a275656_publication/AUTHENTICATED_SOURCE_READBACK.json")),
    "control_head": CONTROL, "control_revision": 588,
    "A267861_request_preserved_pending": True, "completed_results_preserved": True,
    "actual_lean_verdict": "pending", "remote_mutations": False,
}
save("PACKAGE_BINDINGS.json", package)
print(json.dumps(package, indent=2))
