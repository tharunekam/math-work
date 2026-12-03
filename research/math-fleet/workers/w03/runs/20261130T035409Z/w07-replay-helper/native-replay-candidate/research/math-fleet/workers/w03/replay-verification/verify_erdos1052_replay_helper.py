"""One reviewed w03 helper check through the unchanged pinned official checker."""
import hashlib
import importlib.util
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
OWNER = "tharunekam/open-math-agents"
BRANCH = "refs/heads/research/math-fleet/w03"
TARGET = "Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H1"
PROOF_PATH = f"proofs/{TARGET}.lean"
WORKFLOW_PATH = ".github/workflows/math-fleet-w03-erdos1052-replay-helper.yml"
DRIVER_PATH = "research/math-fleet/workers/w03/replay-verification/verify_erdos1052_replay_helper.py"
VERIFIER_COMMIT = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
VERIFIER_SHA256 = "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c"
LOCK_SHA256 = "6204fd8ad66396e87a66b0bfa5ed925714d93dde755d9c7b797fde6fc54133d6"
FC_MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
PROOF_SHA256 = "ab2bb4cb98b9e7388f2230ef9fdb80aa74775e20b1e0a88ad71319b89908991a"
PROOF_BLOB = "a53f23b2a8ce70db4646e2fd8c19fbc7a2df86ea"
SOURCE_COMMIT = "449ed3ebf58eaf5707718023031939a2887cfb79"
PARENT_PATH = "reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean"
PARENT_BLOB = "39c3b79102e2499a996e5e54c6b69e6782e95088"
IMPORT = "OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47"
TYPE = "OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R47.H1"
GUARD = f"example : _root_.{TYPE} := _root_.OMA.solution"
SUFFIX = ("\n" + GUARD + "\n#print axioms OMA.solution\n").encode()
COMPILED_SHA256 = "3d33d96a57f5c86ca2a533ad2a7020f30686a7064eb12e3901cd572ceb09944d"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_verifier():
    root = Path(os.environ["GITHUB_WORKSPACE"])
    source = root / "control/research/math-fleet/verifier/verify.py"
    require(hashlib.sha256(source.read_bytes()).hexdigest() == VERIFIER_SHA256, "frozen verifier bytes changed")
    lock = root / "control/research/math-fleet/tools/runtime_lock.sh"
    require(hashlib.sha256(lock.read_bytes()).hexdigest() == LOCK_SHA256, "runtime lock bytes changed")
    spec = importlib.util.spec_from_file_location("frozen_verifier", source)
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    verifier.head(verifier.CONTROL, VERIFIER_COMMIT)
    # Same immutable checker commit and bytes, obtained only from the permitted repository.
    verifier.PINS["checker_repository"] = OWNER
    return verifier


def source_contract(v):
    d = v.request()
    require(d["target_id"] == TARGET and d["proof_path"] == PROOF_PATH, "wrong helper target/path")
    require(d["source_repository"] == OWNER and d["source_commit"] == SOURCE_COMMIT, "wrong source snapshot")
    require(d["proof_sha256"] == PROOF_SHA256 and d["proof_git_blob"] == PROOF_BLOB, "unreviewed proof bytes")
    v.head(v.SOURCE, d["source_commit"])
    proof = v.git(v.SOURCE, "show", "HEAD:" + PROOF_PATH).stdout
    v.verify_source_bytes(d, proof)
    require(v.digest(proof + SUFFIX) == COMPILED_SHA256, "fixed compiled-input identity changed")
    return d, proof


def validate(v):
    require(os.environ.get("GITHUB_REPOSITORY") == OWNER, "wrong repository")
    require(os.environ.get("GITHUB_REF") == BRANCH and os.environ.get("GITHUB_EVENT_NAME") == "push", "wrong branch/event")
    require(re.fullmatch(r"[0-9a-f]{40}", SOURCE_COMMIT), "actual immutable source commit has not been supplied")
    commit = os.environ["GITHUB_SHA"]
    request_checkout = v.ROOT / "request"
    v.head(request_checkout, commit)
    parents = v.git(request_checkout, "rev-list", "--parents", "-n", "1", "HEAD").stdout.decode().split()
    require(len(parents) == 2, "request commit must have exactly one parent")
    event = v.read_json(os.environ["GITHUB_EVENT_PATH"])
    require(not event.get("forced") and not event.get("deleted"), "forced/deleted request")
    require(event.get("before") == parents[1] and event.get("after") == commit, "request push must contain one commit")
    changed = set(v.git(request_checkout, "diff", "--name-only", parents[1], commit).stdout.decode().splitlines())
    require(changed and changed <= {WORKFLOW_PATH, DRIVER_PATH}, "publish source first; request may change only workflow/driver")
    request = {**v.PINS, "schema_version": 1, "purpose": "proof_verification",
               "request_id": "w03-erdos1052-replay-helper-" + commit, "target_id": TARGET,
               "source_repository": OWNER, "source_commit": SOURCE_COMMIT, "proof_path": PROOF_PATH,
               "proof_git_blob": PROOF_BLOB, "proof_sha256": PROOF_SHA256}
    v.write_json("request.json", request)
    v.write_json("validation.json", {
        "status": "validated", "verification_key": v.verification_key(v.request()),
        "request_sha256": v.digest((v.OUT / "request.json").read_bytes()),
        "parent_reduction_git_blob": PARENT_BLOB, "changed_paths": sorted(changed),
        "helper_driver_sha256": v.digest((request_checkout / DRIVER_PATH).read_bytes()),
        "helper_workflow_sha256": v.digest((request_checkout / WORKFLOW_PATH).read_bytes()),
    })
    v.outputs({"source_commit": SOURCE_COMMIT})


def prepare(v):
    _, proof = source_contract(v)
    parent_blob = v.git(v.CHECKER, "rev-parse", "HEAD:" + PARENT_PATH).stdout.decode().strip()
    require(parent_blob == PARENT_BLOB, "pinned checker parent reduction changed")
    v.prepare()
    source_contract(v)
    lint = v.read_json(v.OUT / "lint.json")
    require(all(lint.get(k) == value for k, value in {
        "type": "step", "theorem": "OMA.solution", "imports": IMPORT,
        "target": TYPE, "prerequisite": PARENT_PATH, "polarity": "proof"}.items()), "official target metadata changed")
    expected, guard = v.expected_submission(lint, proof)
    require(expected == proof + SUFFIX and guard == GUARD, "official guard differs from the original failed attempt")
    require(v.digest((v.FC / "lake-manifest.json").read_bytes()) == FC_MANIFEST_SHA256, "full dependency manifest changed")
    v.write_json("helper-contract.json", {
        "scope": "w03_complementary_verification_of_w07_repair", "proof_sha256": PROOF_SHA256,
        "proof_git_blob": PROOF_BLOB, "parent_reduction_git_blob": PARENT_BLOB,
        "guard_suffix_sha256": v.digest(SUFFIX), "compiled_sha256": COMPILED_SHA256,
        "original_failed_run": 46382073872, "owner_branch_mutated": False,
        "owner_target_lease_mutated": False, "normal_proof_pr_created": False,
    })


def environment(v):
    v.environment()
    report = v.read_json(v.OUT / "environment.json")
    require(LEAN_COMMIT in report["versions"]["lean"], "actual Lean compiler commit changed")
    require(v.digest((v.FC / "lake-manifest.json").read_bytes()) == FC_MANIFEST_SHA256, "full dependency manifest changed")
    v.write_json("helper-environment.json", {"status": "validated", "fc_manifest_sha256": FC_MANIFEST_SHA256,
                                            "environment_sha256": v.digest((v.OUT / "environment.json").read_bytes())})


def check(v):
    source_contract(v)
    require(v.read_json(v.OUT / "helper-environment.json")["status"] == "validated", "environment not validated")
    names = {"HOME", "PATH", "LANG", "LC_ALL", "TMPDIR", "ELAN_HOME", "OMA_FC", "GITHUB_WORKSPACE"}
    safe = {key: value for key, value in os.environ.items() if key in names}
    safe.update(LEAN_NUM_THREADS="1", GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null")
    v.write_json("helper-check-environment.json", {"forwarded_names": sorted(safe), "credential_environment_forwarded": False})
    os.environ.clear()
    os.environ.update(safe)
    return v.check()


def finalize(v):
    v.finalize()
    official = v.read_json(v.OUT / "result.json")
    result = {"status": "fault", "scope": "w03_complementary_verification_of_w07_repair",
              "official_checker_used": True, "upstream_acceptance_observed": False,
              "catalog_target_completed": False, "owner_target_lease_mutated": False,
              "normal_proof_pr_created": False, "official_result": official}
    try:
        require(official["status"] == "accepted", "pinned official verification did not accept")
        d, proof = source_contract(v)
        env = v.read_json(v.OUT / "helper-environment.json")
        require(env["status"] == "validated" and env["fc_manifest_sha256"] == FC_MANIFEST_SHA256 and
                env["environment_sha256"] == v.digest((v.OUT / "environment.json").read_bytes()), "environment evidence changed")
        validation = v.read_json(v.OUT / "validation.json")
        require(validation["status"] == "validated" and validation["verification_key"] == v.verification_key(d) and
                validation["request_sha256"] == v.digest((v.OUT / "request.json").read_bytes()), "request evidence changed")
        request_checkout = v.ROOT / "request"
        v.head(request_checkout, os.environ["GITHUB_SHA"])
        require(validation["helper_driver_sha256"] == v.digest((request_checkout / DRIVER_PATH).read_bytes()) and
                validation["helper_workflow_sha256"] == v.digest((request_checkout / WORKFLOW_PATH).read_bytes()), "helper runtime changed")
        require((v.OUT / "compiled-submission.lean").read_bytes() == proof + SUFFIX, "actual compiler input differs from fixed guard/source")
        require((v.OUT / "guard.lean").read_bytes() == (GUARD + "\n").encode(), "actual guard changed")
        checker_exit = v.read_json(v.OUT / "checker-exit.json")
        require(type(checker_exit["exit_code"]) is int and checker_exit["exit_code"] == 0, "checker did not succeed")
        require(checker_exit["argv"] == ["bash", "tools/check.sh", PROOF_PATH, str(v.OUT / "verdict.json")], "wrong checker invocation")
        real_lake = str(Path(os.environ["ELAN_HOME"]) / "bin/lake")
        for name, prefix in (("build-invocation.json", [real_lake, "build", IMPORT]),
                             ("proof-invocation.json", [real_lake, "env", "lean"])):
            invocation = v.read_json(v.OUT / name)
            require(type(invocation["exit_code"]) is int and invocation["exit_code"] == 0, "invocation did not succeed")
            require(invocation["cwd"] == str(v.FC) and invocation["argv"][:len(prefix)] == prefix, "wrong compiler invocation")
            if name == "build-invocation.json":
                require(invocation["argv"] == prefix, "unexpected import-build arguments")
            else:
                require(len(invocation["argv"]) == 4 and re.fullmatch(r"OMASubmission_[0-9]+\.lean", invocation["argv"][3]), "unexpected proof arguments")
            require(invocation.get("lean_num_threads") == "1", "wrong compiler thread bound")
        require(v.read_json(v.OUT / "proof-invocation.json")["compiled_sha256"] == COMPILED_SHA256, "invocation input hash changed")
        require(v.read_json(v.OUT / "helper-check-environment.json")["credential_environment_forwarded"] is False, "credential environment was forwarded")
        result.update(status="kernel_checked", verification_key=v.verification_key(d),
                      proof_sha256=PROOF_SHA256, compiled_sha256=COMPILED_SHA256,
                      guard_bytes_verified=True, axioms=official["axioms"])
    except Exception as error:
        result.update(status="rejected" if official.get("status") == "rejected" else "fault", reason=str(error))
    v.write_json("helper-result.json", result)
    lines = [f"{v.digest(p.read_bytes())}  {p.relative_to(v.OUT)}" for p in sorted(v.OUT.rglob("*"))
             if p.is_file() and p.name != "SHA256SUMS"]
    (v.OUT / "SHA256SUMS").write_text("\n".join(lines) + "\n")


def report(v):
    for name in ("helper-result.json", "result.json", "adapter-error.json", "lint.json", "verdict.json",
                 "build.log", "proof.log", "guard.lean", "axioms.json"):
        path = v.OUT / name
        if path.is_file():
            data = path.read_bytes()
            print(f"=== {name} sha256={v.digest(data)} ===")
            for line in data[-16000:].decode(errors="replace").splitlines():
                print("    " + line)


def main():
    v = load_verifier()
    command = sys.argv[1]
    if command == "gate":
        return 0 if v.read_json(v.OUT / "helper-result.json")["status"] == "kernel_checked" else 1
    commands = {"validate": validate, "prepare": prepare, "environment": environment, "check": check, "finalize": finalize, "report": report}
    try:
        return commands[command](v) or 0
    except Exception as error:
        v.write_json("adapter-error.json", {"phase": command, "error": str(error)})
        raise


if __name__ == "__main__":
    sys.exit(main())
