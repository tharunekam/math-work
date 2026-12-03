#!/usr/bin/env python3
"""Audit the existing Erdos386 CI artifact; never execute Lean or artifact code."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import stat
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
REPO = "tharunekam/open-math-agents"
COMMIT = "6241d16736a11fba205175f4c8fc59e253c7c576"
TARGET = "Erdos386.erdos_386.variants.forall.R1.H1"
PROOF_SHA = "d7f0fb23af15cf3c80dc03de661054856a62d6e9caeac1b96514f9e1b8f894b2"
PROOF_BLOB = "3af10fba1e5bc582b3bc421d902358224bb099f2"
ZIP_SHA = "adf8810a9f91052bd206e683bca21bcf97c26cf1deb89723d21e94f47327c9de"
GUARD = "example : _root_.OMA.R_Erdos386_erdos_386_variants_forall_R1.H1 := _root_.OMA.solution"
PINS = {
    "checker_repository": REPO,
    "checker_commit": "e191f84ed55c2358d609a1160837cbc1397e06bd",
    "formal_conjectures_repository": "google-deepmind/formal-conjectures",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
}
VERIFIER = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
REDUCTION = "f2d927ee05b287659bb3b02ce45a606f44dba3e2"
ALLOWED = ["Classical.choice", "Quot.sound", "propext"]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def no_duplicates(pairs):
    out = {}
    for key, value in pairs:
        assert key not in out, ("duplicate JSON key", key)
        out[key] = value
    return out

def parse(raw):
    return json.loads(raw, object_pairs_hook=no_duplicates)

def safe_name(name):
    p = PurePosixPath(name)
    assert name and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in name and str(p) == name
    return name

parser = argparse.ArgumentParser()
parser.add_argument("archive", type=Path)
parser.add_argument("extracted", type=Path)
args = parser.parse_args()

archive = args.archive.read_bytes()
assert sha(archive) == ZIP_SHA
api = parse((HERE / "ARTIFACT_API_METADATA.json").read_bytes())
assert api["total_count"] == 1
remote = api["artifacts"][0]
assert remote["id"] == 15353947835 and remote["size_in_bytes"] == len(archive)
assert remote["digest"] == "sha256:" + ZIP_SHA and remote["expired"] is False
assert remote["name"] == "math-fleet-w01-erdos386-forall-" + COMMIT + "-1"
assert remote["workflow_run"]["id"] == 46369437107
assert remote["workflow_run"]["head_sha"] == COMMIT
assert remote["workflow_run"]["head_branch"] == "research/math-fleet/w01"

with ZipFile(args.archive) as z:
    infos = z.infolist()
    names = [safe_name(i.filename) for i in infos]
    assert len(names) == len(set(names)) == 22
    assert all(stat.S_ISREG(i.external_attr >> 16) for i in infos)
    files = {name: z.read(name) for name in names}

manifest = {}
for line in files["SHA256SUMS"].decode("ascii").splitlines():
    m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
    assert m, line
    name = safe_name(m[2])
    assert name not in manifest
    manifest[name] = m[1]
assert set(manifest) == set(files) - {"SHA256SUMS"}
assert len(manifest) == 21
assert all(sha(files[name]) == digest for name, digest in manifest.items())
assert not args.extracted.is_symlink()
extracted = {}
for path in args.extracted.rglob("*"):
    assert not path.is_symlink(), str(path)
    if path.is_file():
        extracted[path.relative_to(args.extracted).as_posix()] = path.read_bytes()
assert extracted == files

for manifest_name in ("SOURCE_HASHES.json", "ADDITIONAL_BLOBS.json"):
    for entry in parse((HERE / manifest_name).read_bytes()):
        raw = (HERE / entry["file"]).read_bytes()
        assert blob(raw) == entry["git_blob"]
        if "sha256" in entry:
            assert sha(raw) == entry["sha256"]

source_review_raw = (HERE / "REVIEW.json").read_bytes()
assert sha(source_review_raw) == "2bef6b292bbbb7781447a8cb51bba17e8074922bd75c00b2ff456388f94f87e2"
source_review = parse(source_review_raw)
assert source_review["verdict"] == "pass_source_review"
source = files["source.lean"]
assert len(source) == 2438 and sha(source) == PROOF_SHA and blob(source) == PROOF_BLOB
assert source == (HERE / "candidate.lean").read_bytes()
assert files["guard.lean"] == (GUARD + "\n").encode()
expected_compiled = source + ("\n" + GUARD + "\n#print axioms OMA.solution\n").encode()
assert files["compiled-submission.lean"] == expected_compiled

j = {name: parse(raw) for name, raw in files.items() if name.endswith(".json")}
request = j["request.json"]
assert {key: request[key] for key in PINS} == PINS
assert request["source_repository"] == REPO and request["source_commit"] == COMMIT
assert request["target_id"] == TARGET and request["proof_path"] == "proofs/" + TARGET + ".lean"
assert request["proof_sha256"] == PROOF_SHA and request["proof_git_blob"] == PROOF_BLOB
assert request["purpose"] == "proof_verification" and request["schema_version"] == 1
assert request["request_id"] == "w01-erdos386-forall-" + COMMIT
key_fields = {key: request[key] for key in (*PINS, "proof_path", "proof_sha256")}
verification_key = sha(json.dumps(key_fields, sort_keys=True, separators=(",", ":")).encode())
validation, provenance = j["validation.json"], j["provenance.json"]
assert validation["status"] == "validated"
assert validation["request_sha256"] == sha(files["request.json"])
assert validation["parent_reduction_git_blob"] == REDUCTION
assert validation["upstream_verifier_commit_in_owner_repository"] == VERIFIER
assert validation["owner_driver_sha256"] == sha((HERE / "verify_erdos386_forall.py").read_bytes())
assert validation["owner_workflow_sha256"] == sha((HERE / "math-fleet-w01-erdos386-forall-verify.yml").read_bytes())
assert provenance["request"] == request and provenance["workflow_commit"] == COMMIT
assert provenance["run_id"] == "46369437107" and provenance["run_attempt"] == "1"
assert provenance["run_url"] == "https://github.com/" + REPO + "/actions/runs/46369437107"
assert provenance["lean_num_threads"] == "1"
assert provenance["scope"] == "fork_ci_verification"
assert provenance["upstream_acceptance_observed"] is False
for remote_name, local_name in {
    "tools/check.sh": "official_check.sh",
    "tools/lint.py": "official_lint.py",
    "tools/oma_audit.lean": "official_oma_audit.lean",
}.items():
    assert provenance["checker_sha256"][remote_name] == sha((HERE / local_name).read_bytes())
for remote_name, local_name in {
    ".github/workflows/math-fleet-verify.yml": "frozen_workflow.yml",
    "research/math-fleet/verifier/lake-log.py": "frozen_lake-log.py",
    "research/math-fleet/verifier/verify.py": "frozen_verify.py",
}.items():
    assert provenance["verifier_files_sha256"][remote_name] == sha((HERE / local_name).read_bytes())
assert files["bin/lake"] == (HERE / "frozen_lake-log.py").read_bytes()

fc_manifest_raw = (HERE / "fc_lake-manifest.json").read_bytes()
fc_manifest = parse(fc_manifest_raw)
assert provenance["fc_manifest_sha256"] == sha(fc_manifest_raw)
assert (HERE / "fc_lean-toolchain").read_text().strip() == PINS["lean_toolchain"]
packages = {p["name"]: p["rev"] for p in fc_manifest["packages"]}
assert len(packages) == len(fc_manifest["packages"]) == 9
assert j["environment.json"]["packages"] == packages
assert packages["mathlib"] == PINS["mathlib_commit"]
versions = j["environment.json"]["versions"]
assert re.search(r"version 4\.33\.1(?:[, )])", versions["lean"])
assert "Lean version 4.33.1" in versions["lake"]
assert j["environment.json"]["elan_bootstrap_commit"] == "3cc76985a1becb3c03cd65c1c5007e6f186ae474"

lint, verdict, result = j["lint.json"], j["verdict.json"], j["result.json"]
assert lint["file"] == request["proof_path"] and lint["problem"] == TARGET
assert lint["type"] == "step" and lint["polarity"] == "proof" and lint["ok"] is True
assert lint["theorem"] == "OMA.solution" and lint["errors"] == []
assert lint["imports"] == "OMAReductions.R_Erdos386_erdos_386_variants_forall_R1"
assert lint["target"] == "OMA.R_Erdos386_erdos_386_variants_forall_R1.H1"
assert lint["prerequisite"] == "reductions/Erdos386.erdos_386.variants.forall.R1.lean"
assert not lint.get("skipAxiomsOf")
assert all(verdict[key] == value for key, value in lint.items())
for filename in ("lint-exit.json", "build-invocation.json", "proof-invocation.json", "checker-exit.json"):
    assert j[filename]["exit_code"] == 0
build, proof, checker = j["build-invocation.json"], j["proof-invocation.json"], j["checker-exit.json"]
assert build["argv"][1:] == ["build", lint["imports"]]
assert proof["argv"][1:3] == ["env", "lean"] and len(proof["argv"]) == 4
assert re.fullmatch(r"OMASubmission_[0-9]+\.lean", proof["argv"][3])
assert build["argv"][0] == proof["argv"][0] and build["argv"][0].endswith("/.elan/bin/lake")
assert build["cwd"] == proof["cwd"] and build["cwd"].endswith("/fc")
assert checker["argv"][:3] == ["bash", "tools/check.sh", request["proof_path"]]
assert checker["argv"][3].endswith("/evidence/verdict.json")
assert build["lean_num_threads"] == proof["lean_num_threads"] == "1"
assert proof["compiled_sha256"] == sha(expected_compiled)
assert datetime.fromisoformat(build["started_at"]) <= datetime.fromisoformat(build["finished_at"])
assert datetime.fromisoformat(build["finished_at"]) <= datetime.fromisoformat(proof["started_at"])
assert datetime.fromisoformat(proof["started_at"]) <= datetime.fromisoformat(proof["finished_at"])
assert datetime.fromisoformat(proof["finished_at"]) <= datetime.fromisoformat(result["finished_at"])
assert b"Build completed successfully (8988 jobs)." in files["build.log"]
log = files["proof.log"].decode()
reports = re.findall(r"^'OMA\.solution' depends on axioms: \[([^\]]*)\]$", log, re.MULTILINE)
assert len(reports) == 1 and log.count("'OMA.solution'") == 1
actual_axioms = sorted(part.strip() for part in reports[0].split(","))
assert actual_axioms == ALLOWED
actual_report = "'OMA.solution' depends on axioms: [" + reports[0] + "]"
assert j["axioms.json"] == {"theorem": "OMA.solution", "axioms": ALLOWED, "actual_report": actual_report}
assert not re.search(r"(^|:)\d+:\d+: error", log, re.MULTILINE)
assert verdict["log"] == log.rstrip("\n")
assert verdict["verdict"] == "accepted"
assert result["status"] == result["official_checker_verdict"] == "accepted"
assert result["checker_exit_code"] == 0 and result["guard_bytes_verified"] is True
assert result["axioms"] == ALLOWED and result["scope"] == "fork_ci_verification"
assert result["upstream_acceptance_observed"] is False
assert all(obj["verification_key"] == verification_key for obj in (validation, provenance, result))

report = {
    "schema_version": 1,
    "review_kind": "independent_existing_ci_artifact_audit",
    "reviewer_role": "Independent proof reviewer",
    "reviewed_at": datetime.now(timezone.utc).isoformat(),
    "verdict": "pass",
    "repository": REPO,
    "target": TARGET,
    "source_review": {"file": "REVIEW.json", "sha256": sha(source_review_raw), "verdict": "pass_source_review"},
    "artifact": {
        "id": remote["id"], "run_id": 46369437107, "run_attempt": 1,
        "name": remote["name"], "head_commit": COMMIT,
        "run_url": provenance["run_url"],
        "metadata_url": "https://api.github.com/" + "repos/" + REPO + "/actions/runs/46369437107/artifacts",
        "archive_sha256": ZIP_SHA, "archive_bytes": len(archive),
        "github_reported_digest_matched": True,
        "archive_files": len(files), "manifest_entries": len(manifest),
        "all_manifest_hashes_match": True, "manifest_covers_all_other_files": True,
        "extracted_files_identical_to_archive": True,
        "no_duplicate_or_unsafe_archive_paths": True,
    },
    "source_binding": {
        "path": request["proof_path"], "git_blob": PROOF_BLOB,
        "sha256": PROOF_SHA, "bytes": len(source),
        "matches_independently_reviewed_committed_source": True,
        "compiled_sha256": sha(expected_compiled), "compiled_bytes": len(expected_compiled),
        "compiled_bytes_equal_source_plus_exact_guard_and_axiom_command": True,
        "guard": GUARD, "guard_sha256": sha(files["guard.lean"]),
        "audit_command": "#print axioms OMA.solution", "axiom_skip_exception": False,
    },
    "execution": {
        "lint_exit_code": 0, "build_exit_code": 0, "proof_exit_code": 0, "checker_exit_code": 0,
        "official_checker_verdict": verdict["verdict"], "adapter_status": result["status"],
        "build_completed_jobs": 8988, "invocation_timestamps_consistent": True,
        "actual_axiom_report": actual_report, "axioms": actual_axioms,
        "unique_complete_axiom_report": True, "proof_log_sha256": sha(files["proof.log"]),
        "proof_log_warning": "A module-docstring style warning only; no compiler error.",
    },
    "pins": {
        **PINS, "verifier_commit": VERIFIER, "parent_reduction_git_blob": REDUCTION,
        "wrapper_sha256": validation["owner_driver_sha256"],
        "workflow_sha256": validation["owner_workflow_sha256"],
        "checker_files_sha256": provenance["checker_sha256"],
        "verifier_files_sha256": provenance["verifier_files_sha256"],
        "fc_manifest_sha256": provenance["fc_manifest_sha256"],
        "fc_dependency_revisions": packages, "actual_versions": versions,
        "recorded_catalog_sha256": provenance["catalog_sha256"],
    },
    "provenance_checks": {
        "request_and_provenance_agree": True,
        "verification_key": verification_key, "verification_key_independently_recomputed": True,
        "checker_and_verifier_file_hashes_match_independently_fetched_pinned_bytes": True,
        "logger_bytes_match_frozen_source": True,
        "environment_matches_all_nine_pinned_manifest_packages": True,
        "wrapper_workflow_and_parent_match_prior_source_review": True,
        "catalog_identity_basis": "Reviewed verifier requires the exact clean checker checkout and records the catalog digest. The target reduction bytes were independently fetched; the full catalog was not downloaded again.",
    },
    "scope": {
        "existing_kernel_and_official_checker_evidence_verified": True,
        "lean_reruns": 0, "evidence_bytes_modified": False, "remote_mutations": False,
        "upstream_acceptance_claimed": False, "parent_conjecture_closed": False,
        "mathematical_conclusion": "The exact conditional reconstruction H1 is accepted under the pinned checker. H2 and the parent conjecture remain unresolved.",
    },
    "blocking_findings": [],
    "audit_script": {"file": Path(__file__).name, "sha256": sha(Path(__file__).read_bytes())},
    "artifact_file_sha256": {name: sha(data) for name, data in sorted(files.items())},
}
out = HERE / "ARTIFACT_REVIEW.json"
out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"verdict": report["verdict"], "file": out.name, "bytes": out.stat().st_size,
                  "sha256": sha(out.read_bytes()), "manifest_entries_checked": len(manifest)}, indent=2))
