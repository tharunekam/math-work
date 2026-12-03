"""Bind a w08 request to the frozen official verifier and an exact source commit."""
import hashlib
import importlib.util
import os
import sys
from pathlib import Path

OWNER = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w08"
TARGET = "oeis-a343387.R1.H1"
PROOF_PATH = f"proofs/{TARGET}.lean"
VERIFIER_COMMIT = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
VERIFIER_SHA256 = "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c"
LAKE_LOG_SHA256 = "5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac"
REDUCTION_PATH = "reductions/oeis-a343387.R1.lean"
REDUCTION_BLOB = "9563861c5338558bef8a9c225fdb885f276fcfc4"
WORKFLOW_PATH = ".github/workflows/math-fleet-w08-a343387-verify.yml"
DRIVER_PATH = "research/math-fleet/workers/w08/a343387-verifier/verify_request.py"
REQUEST_PATH = "research/math-fleet/workers/w08/a343387-verifier/request.json"


def load_verifier():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    source = root / "control/research/math-fleet/verifier/verify.py"
    lake_log = root / "control/research/math-fleet/verifier/lake-log.py"
    if hashlib.sha256(source.read_bytes()).hexdigest() != VERIFIER_SHA256:
        raise ValueError("frozen verifier bytes changed")
    if hashlib.sha256(lake_log.read_bytes()).hexdigest() != LAKE_LOG_SHA256:
        raise ValueError("frozen lake logger bytes changed")
    spec = importlib.util.spec_from_file_location("frozen_verifier", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.head(module.CONTROL, VERIFIER_COMMIT)
    # Same repository routing override as the accepted Erdős386 owner adapter.
    # Official checker bytes, validation, compilation, guard, and audit remain unchanged.
    module.PINS["checker_repository"] = OWNER
    return module


def validate(verifier):
    verifier.require(os.environ.get("GITHUB_REPOSITORY") == OWNER, "wrong repository")
    verifier.require(os.environ.get("GITHUB_REF") == BRANCH, "wrong branch")
    verifier.require(os.environ.get("GITHUB_EVENT_NAME") == "push", "wrong event")
    owner = verifier.ROOT / "owner"
    commit = os.environ["GITHUB_SHA"]
    verifier.head(owner, commit)
    parent = verifier.git(owner, "rev-parse", "HEAD^1").stdout.decode().strip()
    event = verifier.read_json(os.environ["GITHUB_EVENT_PATH"])
    verifier.require(not event.get("forced") and not event.get("deleted"), "forced/deleted request push")
    verifier.require(event.get("before") == parent and event.get("after") == commit,
                     "push must contain exactly one new commit")
    entry = verifier.git(owner, "ls-tree", "HEAD", "--", REQUEST_PATH).stdout.decode().strip().split(None, 3)
    verifier.require(len(entry) == 4 and entry[0] == "100644" and entry[1] == "blob"
                     and entry[3] == REQUEST_PATH, "request must be a regular Git blob")
    raw = verifier.git(owner, "show", "HEAD:" + REQUEST_PATH).stdout
    verifier.require(verifier.blob_id(raw) == entry[2], "request Git blob mismatch")
    request = verifier.validate_request(raw)
    verifier.require(request["source_repository"] == OWNER, "proof must be in the owner repository")
    verifier.require(request["target_id"] == TARGET and request["proof_path"] == PROOF_PATH,
                     "wrong exact target")
    verifier.OUT.mkdir(parents=True, exist_ok=True)
    (verifier.OUT / "request.json").write_bytes(raw)
    verifier.write_json("validation.json", {
        "status": "validated",
        "verification_key": verifier.verification_key(request),
        "request_sha256": verifier.digest(raw),
        "request_git_blob": entry[2],
        "source_commit": request["source_commit"],
        "owner_workflow_commit": commit,
        "parent_reduction_git_blob": REDUCTION_BLOB,
        "upstream_verifier_commit_in_owner_repository": VERIFIER_COMMIT,
        "owner_driver_sha256": verifier.digest((owner / DRIVER_PATH).read_bytes()),
        "owner_workflow_sha256": verifier.digest((owner / WORKFLOW_PATH).read_bytes()),
    })
    verifier.outputs({
        "source_repository": OWNER,
        "source_commit": request["source_commit"],
        "proof_path": PROOF_PATH,
    })


def prepare(verifier):
    request = verifier.request()
    verifier.require(request["source_repository"] == OWNER and request["target_id"] == TARGET,
                     "wrong exact request")
    parent = verifier.git(verifier.CHECKER, "rev-parse", "HEAD:" + REDUCTION_PATH)
    verifier.require(parent.stdout.decode().strip() == REDUCTION_BLOB, "parent reduction changed")
    verifier.prepare()


def report(verifier):
    for name in ("result.json", "adapter-error.json", "validation.json", "lint.json", "verdict.json",
                 "build.log", "proof.log", "guard.lean", "axioms.json"):
        path = verifier.OUT / name
        if path.is_file():
            data = path.read_bytes()
            print(f"=== {name}  sha256={hashlib.sha256(data).hexdigest()} ===")
            for line in data[-16000:].decode(errors="replace").splitlines():
                print("    " + line)


def main():
    verifier = load_verifier()
    command = sys.argv[1]
    if command in {"validate", "prepare"}:
        try:
            {"validate": validate, "prepare": prepare}[command](verifier)
        except Exception as error:
            verifier.write_json("adapter-error.json", {"phase": command, "error": str(error)})
            raise
        return 0
    if command == "report":
        report(verifier)
        return 0
    # The frozen verifier supplies environment/check/finalize/gate unchanged.
    return verifier.main()


if __name__ == "__main__":
    sys.exit(main())
