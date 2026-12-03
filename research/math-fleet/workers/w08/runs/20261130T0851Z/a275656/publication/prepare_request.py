"""Prepare the exact A275656 request locally; never invoke Lean or remote tools."""
from pathlib import Path
import hashlib
import importlib.util
import json

ROOT = Path(__file__).resolve().parent.parent
OUT = Path(__file__).resolve().parent
SOURCE_S = "664e9ad7eb46288a9344fe949067646072351a60"
BASE = "0359fcdc807047ee0eda3b5c83418506e3ac8874"
TARGET = "oeis-a275656.R1.H1"
PROOF_SHA = "848cdb678bf9e127d6b3fa5df1ddd28a5dd88aca65934efe1669603adaef1aa0"
PROOF_BLOB = "32e868cd2bc45ad7e32ad61b4cd17186292ef291"
VERIFIER_SHA = "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c"
DRIVER_SHA = "ce59299ecead9722250b36a955d206bb147f9c8470ec1223471cf95b693a40c4"
WORKFLOW_SHA = "ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def save(name, value, *, sort_keys=False):
    data = (json.dumps(value, indent=2, sort_keys=sort_keys) + "\n").encode()
    path = OUT / name
    if path.exists() and path.read_bytes() != data:
        raise ValueError(f"refusing to replace different immutable artifact: {name}")
    path.write_bytes(data)
    return data


proof = (ROOT / "a275656_finite/proof.lean").read_bytes()
assert sha(proof) == PROOF_SHA
reference = ROOT / "a343387_verification/reference/verify.py"
assert sha(reference.read_bytes()) == VERIFIER_SHA
driver = (ROOT / "a275656_verification/verify_request.py").read_bytes()
assert sha(driver) == DRIVER_SHA
workflow = (ROOT / "w08_finite_verification/math-fleet-w08-finite-verify.yml").read_bytes()
assert sha(workflow) == WORKFLOW_SHA
adapter_review = (ROOT / "a275656_verification_review/ADAPTER_REVIEW.json").read_bytes()
assert sha(adapter_review) == "ae1b8d68465608571fdab110a385381967cea5b9a2cc994509bb73257ede551c"
assert json.loads(adapter_review)["verdict"] == "PASS_NARROW_STATIC_ALLOWLIST_EXTENSION"

spec = importlib.util.spec_from_file_location("frozen_schema_a275656", reference)
verifier = importlib.util.module_from_spec(spec)
spec.loader.exec_module(verifier)
# The established owner adapter routes this frozen checker to the owner repo.
# This modifies only this process's dictionary; the original file is untouched.
verifier.PINS["checker_repository"] = "tharunekam/open-math-agents"
assert verifier.blob_id(proof) == PROOF_BLOB

identity = {
    "schema_version": 1,
    "repository": "tharunekam/open-math-agents",
    "proof_source_commit": SOURCE_S,
    "base_commit": BASE,
    "statement_source_commit": BASE,
    "reduction_source_commit": BASE,
    "branch": "research/math-fleet/w08-a275656-candidate-20261130T1151Z",
    "path": "proofs/oeis-a275656.R1.H1.lean",
    "git_blob": PROOF_BLOB,
    "sha256": PROOF_SHA,
    "bytes": len(proof),
    "exact_source_readback": True,
    "one_added_file_diff": True,
    "remote_observations_authority": "Controller's authenticated source, branch and one-file compare readbacks supplied to this author; no author remote calls.",
    "request_workflow_commit_W": None,
}
save("PROOF_SOURCE_IDENTITY.json", identity)
request = {
    **verifier.PINS,
    "schema_version": 1,
    "purpose": "proof_verification",
    "request_id": "w08-a275656-finite-" + SOURCE_S,
    "target_id": TARGET,
    "source_repository": "tharunekam/open-math-agents",
    "source_commit": SOURCE_S,
    "proof_path": identity["path"],
    "proof_git_blob": PROOF_BLOB,
    "proof_sha256": PROOF_SHA,
}
raw = (json.dumps(request, indent=2, sort_keys=True) + "\n").encode()
assert verifier.validate_request(raw) == request
assert sha(reference.read_bytes()) == VERIFIER_SHA
save("request.json", request, sort_keys=True)
report = {
    "validated_by_frozen_original_validator": True,
    "frozen_validator_commit": "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8",
    "frozen_validator_sha256_before_and_after": VERIFIER_SHA,
    "owner_checker_routing": "tharunekam/open-math-agents",
    "target": TARGET,
    "proof_source_commit_S": SOURCE_S,
    "request_workflow_commit_W": None,
    "request_sha256": sha(raw),
    "request_git_blob": verifier.blob_id(raw),
    "verification_key": verifier.verification_key(request),
    "driver_sha256": DRIVER_SHA,
    "driver_git_blob": verifier.blob_id(driver),
    "workflow_sha256": WORKFLOW_SHA,
    "workflow_unchanged": True,
    "adapter_review_sha256": sha(adapter_review),
    "runtime_check_performed": False,
    "remote_mutations": False,
}
save("REQUEST_SCHEMA_VALIDATION.json", report)
print(json.dumps(report, indent=2))
