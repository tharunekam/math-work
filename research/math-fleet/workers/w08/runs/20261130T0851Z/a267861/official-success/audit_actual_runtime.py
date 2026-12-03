#!/usr/bin/env python3
"""Read-only independent audit of the actual A267861 archive; never invoke Lean."""
from pathlib import Path, PurePosixPath
import datetime as dt
import hashlib
import io
import json
import re
import stat
import zipfile

ROOT = Path(__file__).resolve().parents[1]
OWNER = "tharunekam/open-math-agents"
TARGET = "oeis-a267861.R1.H1"
S = "5da563a78bda37670a3f61af7d41efb95687aa82"
W = "95cd0a5e3a8840e811aaa9efec960f58e4f335ab"
CHECKER = "e191f84ed55c2358d609a1160837cbc1397e06bd"
VERIFIER = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
MODULE = "OMAReductions.R_oeis_a267861_R1"
LEAN_TARGET = "OMA.R_oeis_a267861_R1.H1"
PROOF_PATH = "proofs/oeis-a267861.R1.H1.lean"
REDUCTION = "reductions/oeis-a267861.R1.lean"
REDUCTION_BLOB = "4d38beda0ec0541fc844319e9b2cdffd5c7787d3"
PROOF_SHA = "ec766b9c6608b2346b7934db1af64f298faf56053679c0a325261043244e5cdd"
PROOF_BLOB = "1c6f715ec85b7a8e9df0353e81bf1a86770363da"
REQUEST_SHA = "84796a85c4d13e96ccc71954ed46100ced7ffb7ba03103e643b8d5e3b4881e87"
REQUEST_BLOB = "c63bf859696d6c6ecad7e17026021b8ca2273b48"
ZIP_SHA = "dadaabb91970904fc1c8e81d960a5c5e90ad5861ef8f0ac8175406f58c847972"
DRIVER_SHA = "776a479bf58b235f2a89d1c0c6e057d0fa473b6875bfd05456f881f79b01b45b"
WORKFLOW_SHA = "ec6fd6ca5d344d16e2aecb962430d95bea53d403419e659ffb0d753e02c7ed90"
LOGGER_SHA = "5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac"
PINS = {
    "checker_repository": OWNER,
    "checker_commit": CHECKER,
    "formal_conjectures_repository": "google-deepmind/formal-conjectures",
    "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
    "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
    "lean_toolchain": "leanprover/lean4:v4.33.1",
}
CHECKER_HASHES = {
    "tools/check.sh": "566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6",
    "tools/lint.py": "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee",
    "tools/oma_audit.lean": "a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c",
}
VERIFIER_HASHES = {
    ".github/workflows/math-fleet-verify.yml": "4c907dc10c6c7e483b0b95a7ddee02aa364d735c8e47ce41f3bff90956dfec67",
    "research/math-fleet/verifier/verify.py": "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c",
    "research/math-fleet/verifier/lake-log.py": LOGGER_SHA,
}
PACKAGES = {
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
}
REQUIRED = {
    "SHA256SUMS", "axioms.json", "bin/lake", "build-invocation.json", "build.log",
    "checker-exit.json", "checker.log", "compiled-submission.lean", "environment.json",
    "guard.lean", "lint-exit.json", "lint.json", "lint.stderr.log", "proof-invocation.json",
    "proof.log", "provenance.json", "request.json", "result.json", "setup.log",
    "source.lean", "validation.json", "verdict.json",
}


def need(condition, label):
    if not condition:
        raise ValueError(label)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def pairs(items):
    out = {}
    for k, v in items:
        need(k not in out, "duplicate JSON key: " + k)
        out[k] = v
    return out


def js(b):
    return json.loads(b, object_pairs_hook=pairs)


def timestamp(s):
    return dt.datetime.fromisoformat(s.replace("Z", "+00:00"))


def main():
    expected_raw = (ROOT / "run-evidence/a267861-metadata/expected.json").read_bytes()
    expected = js(expected_raw)
    archive = (ROOT / "run-evidence/a267861-metadata/artifact.zip").read_bytes()
    proof = (ROOT / "a267861_finite/proof.lean").read_bytes()
    request_raw = (ROOT / "a267861_publication/request.json").read_bytes()
    need(len(archive) == 20065 and sha(archive) == ZIP_SHA, "actual archive identity")
    need(len(proof) == 61377 and sha(proof) == PROOF_SHA and blob(proof) == PROOF_BLOB, "frozen proof")
    need(sha(request_raw) == REQUEST_SHA and blob(request_raw) == REQUEST_BLOB, "frozen request")
    fixed = {"target_id": TARGET, "source_commit_S": S, "workflow_commit_W": W,
             "proof_sha256": PROOF_SHA, "proof_git_blob": PROOF_BLOB,
             "request_sha256": REQUEST_SHA, "request_git_blob": REQUEST_BLOB,
             "owner_driver_sha256": DRIVER_SHA, "owner_workflow_sha256": WORKFLOW_SHA}
    need(all(expected[k] == v for k, v in fixed.items()), "authenticated expected identities")
    run, job, artifact = (expected[k] for k in ("actual_run", "actual_job", "actual_artifact"))
    need(run["id"] == job["run_id"] == artifact["workflow_run"]["id"] == 46409554062, "actual run join")
    need(job["id"] == 141816590933 and artifact["id"] == 15375864512, "actual job/artifact")
    need(run["run_attempt"] == job["run_attempt"] == 1 and S != W, "attempt and S/W distinction")
    need(run["repository"]["full_name"] == run["head_repository"]["full_name"] == OWNER, "owner")
    need(run["head_sha"] == job["head_sha"] == artifact["workflow_run"]["head_sha"] == W, "actual workflow W")
    need(run["status"] == job["status"] == "completed" and run["conclusion"] == job["conclusion"] == "success", "completed actual run/job")
    need(run["event"] == "push" and run["head_branch"] == job["head_branch"] == "research/math-fleet/w08", "owned push route")
    need(run["path"] == ".github/workflows/math-fleet-w08-finite-verify.yml" and job["name"] == "verify", "workflow/job route")
    need(artifact["name"] == f"math-fleet-w08-finite-{W}-1" and artifact["size_in_bytes"] == len(archive), "artifact name/size")
    need(artifact["digest"] == "sha256:" + ZIP_SHA and artifact["expired"] is False, "artifact digest/liveness")
    need(artifact["workflow_run"]["repository_id"] == artifact["workflow_run"]["head_repository_id"] == run["repository"]["id"], "artifact owner IDs")
    need(timestamp(job["started_at"]) <= timestamp(artifact["created_at"]) <= timestamp(job["completed_at"]), "artifact created during actual first attempt")
    steps = {s["number"]: s for s in job["steps"]}
    need(len(steps) == len(job["steps"]), "unique step numbers")
    for n in (4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17):
        need(steps[n]["status"] == "completed" and steps[n]["conclusion"] == "success", f"required actual step {n}")
    need(steps[13]["name"] == "Run unmodified official checker and capture complete evidence", "actual checker gate")
    need(steps[17]["name"] == "Require acceptance for the pushed proof", "actual acceptance gate")

    z = zipfile.ZipFile(io.BytesIO(archive))
    infos = z.infolist()
    names = [i.filename for i in infos]
    need(len(names) == len(set(names)) and set(names) in (REQUIRED, REQUIRED | {"elan-init.sh"}), "unique exact artifact members")
    for i in infos:
        p = PurePosixPath(i.filename)
        need(not p.is_absolute() and ".." not in p.parts and p.as_posix() == i.filename and ":" not in i.filename and "\\" not in i.filename, "safe ZIP path")
        need(not i.is_dir() and not stat.S_ISLNK(i.external_attr >> 16) and not (i.flag_bits & 1), "ordinary unencrypted file")
    need(z.testzip() is None, "ZIP CRC")
    payload = {n: z.read(n) for n in names}
    sums = {}
    for line in payload["SHA256SUMS"].decode().splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        need(m is not None and m[2] not in sums, "unique checksum row")
        sums[m[2]] = m[1]
    need(set(sums) == set(names) - {"SHA256SUMS"}, "complete checksum coverage")
    need(all(sha(payload[n]) == h for n, h in sums.items()), "all actual payload checksums")
    need(payload["source.lean"] == proof and payload["request.json"] == request_raw, "exact local source/request bytes")
    docs = {n: js(b) for n, b in payload.items() if n.endswith(".json")}
    request, validation, provenance, env = (docs[n] for n in ("request.json", "validation.json", "provenance.json", "environment.json"))
    need(all(request[k] == v for k, v in PINS.items()), "fixed request pins")
    need(request["source_repository"] == OWNER and request["source_commit"] == S and request["target_id"] == TARGET, "request source S and target")
    need(request["proof_path"] == PROOF_PATH and request["proof_sha256"] == PROOF_SHA and request["proof_git_blob"] == PROOF_BLOB, "request exact proof")
    key_fields = {k: request[k] for k in (*PINS, "proof_path", "proof_sha256")}
    key = sha(json.dumps(key_fields, sort_keys=True, separators=(",", ":")).encode())
    need(key == expected["verification_key"] == validation["verification_key"] == provenance["verification_key"] == docs["result.json"]["verification_key"], "independently recomputed verification key")
    need(validation["status"] == "validated" and validation["source_commit"] == S and validation["owner_workflow_commit"] == W, "validation S/W")
    need(validation["request_sha256"] == REQUEST_SHA and validation["request_git_blob"] == REQUEST_BLOB, "validation exact request")
    need(validation["parent_reduction_path"] == REDUCTION and validation["parent_reduction_git_blob"] == REDUCTION_BLOB, "exact reduction")
    need(validation["owner_driver_sha256"] == DRIVER_SHA and validation["owner_workflow_sha256"] == WORKFLOW_SHA and validation["upstream_verifier_commit_in_owner_repository"] == VERIFIER, "owner driver and frozen verifier")
    need(provenance["request"] == request and provenance["workflow_commit"] == W and provenance["run_id"] == str(run["id"]) and provenance["run_attempt"] == "1", "actual source/workflow/run provenance")
    need(provenance["run_url"] == run["html_url"] and provenance["lean_num_threads"] == "1", "provenance run and threads")
    need(provenance["scope"] == "fork_ci_verification" and provenance["upstream_acceptance_observed"] is False, "scope remains prepublication")
    need(provenance["checker_sha256"] == CHECKER_HASHES and provenance["verifier_files_sha256"] == VERIFIER_HASHES, "unchanged checker/verifier hashes")
    need(provenance["catalog_sha256"] == "ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f", "catalog identity")
    need(provenance["fc_manifest_sha256"] == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9", "formal dependency manifest")
    need(env["packages"] == PACKAGES, "all nine dependency revisions")
    need(env["elan_bootstrap_commit"] == "3cc76985a1becb3c03cd65c1c5007e6f186ae474", "elan pin")
    need(env["versions"]["lean"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)", "actual complete Lean version")
    need(env["versions"]["lake"] == "Lake version 5.0.0-src+819816b (Lean version 4.33.1)" and env["versions"]["elan"] == "elan 4.4.0 (3cc76985a 2026-11-18)", "actual lake/elan versions")
    need(sha(payload["bin/lake"]) == LOGGER_SHA, "exact frozen recording shim")
    if "elan-init.sh" in payload:
        need(sha(payload["elan-init.sh"]) == "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53", "optional bootstrap identity")
    else:
        need(payload["setup.log"] == b"Restored exact cache; dependency and compiler identity checks follow.\n", "actual cache-hit setup")

    guard = f"example : _root_.{LEAN_TARGET} := _root_.OMA.solution\n".encode()
    need(payload["guard.lean"] == guard, "literal root-qualified exact target guard")
    need(payload["compiled-submission.lean"] == proof + b"\n" + guard + b"#print axioms OMA.solution\n", "exact compiled source/guard/print concatenation")
    compiled_hash = sha(payload["compiled-submission.lean"])
    need(docs["proof-invocation.json"]["compiled_sha256"] == compiled_hash, "actual invocation compiled hash")
    exit_files = ("lint-exit.json", "checker-exit.json", "build-invocation.json", "proof-invocation.json")
    need(all(type(docs[f]["exit_code"]) is int and docs[f]["exit_code"] == 0 for f in exit_files), "four real zero exits")
    check_argv = docs["checker-exit.json"]["argv"]
    need(len(check_argv) == 4 and check_argv[:3] == ["bash", "tools/check.sh", PROOF_PATH] and check_argv[3].endswith("/evidence/verdict.json"), "unchanged official checker invocation")
    build, invoke = docs["build-invocation.json"], docs["proof-invocation.json"]
    need(len(build["argv"]) == 3 and build["argv"][0].endswith("/.elan/bin/lake") and build["argv"][1:] == ["build", MODULE], "exact prerequisite build")
    need(len(invoke["argv"]) == 4 and invoke["argv"][0] == build["argv"][0] and invoke["argv"][1:3] == ["env", "lean"] and re.fullmatch(r"OMASubmission_[0-9]+\.lean", invoke["argv"][3]), "actual Lean invocation")
    need(build["cwd"] == invoke["cwd"] and build["cwd"].endswith("/fc") and build["lean_num_threads"] == invoke["lean_num_threads"] == "1", "recorded build environment")
    need(timestamp(build["started_at"]) <= timestamp(build["finished_at"]) <= timestamp(invoke["started_at"]) <= timestamp(invoke["finished_at"]) <= timestamp(artifact["created_at"]), "actual execution chronology")
    need(payload["lint.stderr.log"] == b"" and payload["checker.log"] == b"", "no hidden lint/checker diagnostic")
    for name in ("lint.json", "verdict.json"):
        q = docs[name]
        need(q["file"] == PROOF_PATH and q["problem"] == TARGET and q["target"] == LEAN_TARGET and q["imports"] == MODULE and q["prerequisite"] == REDUCTION, "exact official target " + name)
        need(q["ok"] is True and q["errors"] == [] and q["theorem"] == "OMA.solution" and q["type"] == "step" and q["polarity"] == "proof", "official valid proof " + name)
    report = "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"
    allowed = ["Classical.choice", "Quot.sound", "propext"]
    need(payload["proof.log"].decode().strip() == report and docs["axioms.json"]["actual_report"] == report, "actual complete axiom-print report")
    need(docs["axioms.json"]["theorem"] == "OMA.solution" and docs["axioms.json"]["axioms"] == allowed and docs["verdict.json"]["log"] == report, "allowed exact axiom closure")
    need("sorryAx" not in report and docs["verdict.json"]["verdict"] == "accepted", "official accepted verdict without sorryAx")
    result = docs["result.json"]
    need(result["status"] == result["official_checker_verdict"] == "accepted" and result["checker_exit_code"] == 0 and result["guard_bytes_verified"] is True and result["axioms"] == allowed, "result agrees with direct evidence")
    need(result["upstream_acceptance_observed"] is False and result["new_mathematical_result_claimed"] is False, "no merge/novelty overclaim")

    reference = ROOT / "a343387_verification/reference"
    refs = {"current_check.sh": CHECKER_HASHES["tools/check.sh"], "current_lint.py": CHECKER_HASHES["tools/lint.py"], "current_oma_audit.lean": CHECKER_HASHES["tools/oma_audit.lean"], "verify.py": VERIFIER_HASHES["research/math-fleet/verifier/verify.py"], "lake-log.py": LOGGER_SHA, "generic_workflow.yml": VERIFIER_HASHES[".github/workflows/math-fleet-verify.yml"]}
    need(all(sha((reference / n).read_bytes()) == h for n, h in refs.items()), "independent local frozen-code reference identities")
    need(sha((ROOT / "a267861_verification/verify_request.py").read_bytes()) == DRIVER_SHA and sha((ROOT / "w08_finite_verification/math-fleet-w08-finite-verify.yml").read_bytes()) == WORKFLOW_SHA, "reviewed owner code identities")
    need(blob((ROOT / "a267861_finite/pinned_reduction.lean").read_bytes()) == REDUCTION_BLOB, "literal reduction reference")
    identity = js((ROOT / "a267861_publication/PROOF_SOURCE_IDENTITY.json").read_bytes())
    need(identity["proof_source_commit"] == S and identity["sha256"] == PROOF_SHA and identity["git_blob"] == PROOF_BLOB and identity["exact_source_readback"] is True and identity["one_added_file_diff"] is True, "controller source commit binding")
    prior_review = js((ROOT / "a267861_review/REVIEW.json").read_bytes())
    need(prior_review["proof"]["sha256"] == PROOF_SHA and prior_review["mathematical_checks"]["all_exact_identities_and_side_conditions_pass"] is True, "prior independent arithmetic review same bytes")
    print(json.dumps({"verdict": "PASS_ACTUAL_ARCHIVE_INDEPENDENT_AUDIT", "reviewer": "/root/recover_active_work", "repository": OWNER, "target_id": TARGET, "source_commit_S": S, "workflow_commit_W": W, "run_id": run["id"], "job_id": job["id"], "run_attempt": 1, "artifact_id": artifact["id"], "artifact_bytes": len(archive), "artifact_sha256": ZIP_SHA, "expected_metadata_sha256": sha(expected_raw), "proof_sha256": PROOF_SHA, "proof_git_blob": PROOF_BLOB, "request_sha256": REQUEST_SHA, "request_git_blob": REQUEST_BLOB, "verification_key": key, "payload_count": len(names), "checksum_count": len(sums), "checksums": sums, "compiled_sha256": compiled_hash, "guard_sha256": sha(guard), "four_exit_codes": {f: docs[f]["exit_code"] for f in exit_files}, "axiom_report": report, "axioms": allowed, "packages": PACKAGES, "actual_versions": env["versions"], "cache_hit_without_optional_bootstrap": "elan-init.sh" not in payload, "ordinary_source_review_reused_at_exact_hash": True, "parent_sorry_warning": "Existing imported parent statement warning only; no sorryAx in the compiled solution closure.", "root_AUDIT_json_read_or_imported": False, "generic_auditor_executed": False, "lean_or_proof_execution_performed_by_reviewer": False, "remote_calls_or_mutations": False, "PR_acceptance_or_merge_claimed": False, "H2_or_parent_closed": False}, indent=2))


if __name__ == "__main__":
    main()
