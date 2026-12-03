#!/usr/bin/env python3
"""Audit a real owned-w08 finite-proof artifact; never fetch or run Lean."""
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

OWNER = "tharunekam/open-math-agents"
CHECKER = "e191f84ed55c2358d609a1160837cbc1397e06bd"
VERIFIER = "e7ef1b98250fda5d75b8dfbcb111e063e2d31bf8"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ELAN = "3cc76985a1becb3c03cd65c1c5007e6f186ae474"
ELAN_SCRIPT = "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53"
TARGETS = {
    "oeis-a352632.R1.H1": ("reductions/oeis-a352632.R1.lean", "f8a26420753fc635e55fd4b6b9b8883dc77386f6", "OMA.R_oeis_a352632_R1.H1", "OMAReductions.R_oeis_a352632_R1"),
    "oeis-a343411.R1.H1": ("reductions/oeis-a343411.R1.lean", "0976990df6febd83f3b25b0c43973fa130f4d99a", "OMA.R_oeis_a343411_R1.H1", "OMAReductions.R_oeis_a343411_R1"),
    "oeis-a267861.R1.H1": ("reductions/oeis-a267861.R1.lean", "4d38beda0ec0541fc844319e9b2cdffd5c7787d3", "OMA.R_oeis_a267861_R1.H1", "OMAReductions.R_oeis_a267861_R1"),
    "oeis-a275656.R1.H1": ("reductions/oeis-a275656.R1.lean", "09b71544e25514078575e140b5f17aac66acd2fd", "OMA.R_oeis_a275656_R1.H1", "OMAReductions.R_oeis_a275656_R1"),
    "oeis-a401368.R1.H1": ("reductions/oeis-a401368.R1.lean", "0d9621adf0f84ae72d91086216217e3cf0d8537c", "OMA.R_oeis_a401368_R1.H1", "OMAReductions.R_oeis_a401368_R1"),
}
CHECKER_HASHES = {
    "tools/check.sh": "566f63c7c34f4541181ffa8a3a7bd2705dd59641b08555f93875abc3300124a6",
    "tools/lint.py": "6dcf3edf50353063d982d6f9b54bdfa86bb8ef4772e8df2d0a86ec09302348ee",
    "tools/oma_audit.lean": "a02f308e18dd140361e4a3f32d2f115dea2b9bcc8d699811cf9dcb8da32b506c",
}
VERIFIER_HASHES = {
    ".github/workflows/math-fleet-verify.yml": "4c907dc10c6c7e483b0b95a7ddee02aa364d735c8e47ce41f3bff90956dfec67",
    "research/math-fleet/verifier/verify.py": "dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c",
    "research/math-fleet/verifier/lake-log.py": "5f57b54f98fddf9fa4134c471725fe25e171b8826d1c49c30646940f96d0b8ac",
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
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUIRED = {
    "SHA256SUMS", "source.lean", "request.json", "validation.json", "provenance.json",
    "environment.json", "lint.json", "lint-exit.json", "lint.stderr.log",
    "build-invocation.json", "build.log", "proof-invocation.json", "proof.log",
    "checker-exit.json", "checker.log", "compiled-submission.lean", "guard.lean",
    "axioms.json", "result.json", "verdict.json", "setup.log", "bin/lake",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def read_json(data):
    return json.loads(data, object_pairs_hook=unique)


def positive(value, name):
    require(type(value) is int and value > 0, "missing positive integer: " + name)


def safe_name(name):
    require(isinstance(name, str) and bool(name) and "\\" not in name, "unsafe archive path")
    p = PurePosixPath(name)
    require(bool(p.parts) and not p.is_absolute() and ".." not in p.parts and
            p.as_posix() == name and ":" not in name, "unsafe archive path: " + name)
    return name


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for flag in ("expected", "zip", "proof", "request", "out"):
        ap.add_argument("--" + flag, required=True, type=Path)
    args = ap.parse_args()
    expected_raw = args.expected.read_bytes()
    expected = read_json(expected_raw)
    target = expected["target_id"]
    require(target in TARGETS, "target is outside the target allowlist")
    reduction, reduction_blob, lean_target, module = TARGETS[target]
    for key, length in {
        "source_commit_S": 40, "workflow_commit_W": 40, "proof_sha256": 64,
        "proof_git_blob": 40, "request_sha256": 64, "request_git_blob": 40,
        "verification_key": 64, "owner_driver_sha256": 64, "owner_workflow_sha256": 64,
    }.items():
        require(isinstance(expected.get(key), str) and
                re.fullmatch(r"[0-9a-f]{" + str(length) + "}", expected[key]),
                "missing or invalid expected " + key)
    S, W = expected["source_commit_S"], expected["workflow_commit_W"]
    require(S != W, "proof source S and request workflow W must be distinct")
    run, job, artifact = (expected[k] for k in ("actual_run", "actual_job", "actual_artifact"))
    for obj, fields in ((run, ("id", "run_attempt")), (job, ("id", "run_id", "run_attempt")),
                        (artifact, ("id", "size_in_bytes"))):
        require(isinstance(obj, dict), "authenticated runtime metadata is required")
        for field in fields:
            positive(obj.get(field), field)
    run_url = f"https://github.com/{OWNER}/actions/runs/{run['id']}"
    require(run["status"] == "completed" and run["conclusion"] == "success" and
            run["event"] == "push" and run["head_sha"] == W and
            run["head_branch"] == "research/math-fleet/w08" and
            run["path"] == ".github/workflows/math-fleet-w08-finite-verify.yml" and
            run["html_url"] == run_url, "actual run identity/status mismatch")
    require(job["run_id"] == run["id"] and job["run_attempt"] == run["run_attempt"] and
            job["head_sha"] == W and
            job["status"] == "completed" and job["conclusion"] == "success",
            "actual job identity/status mismatch")
    require(artifact["expired"] is False and
            artifact["workflow_run"]["id"] == run["id"] and
            artifact["workflow_run"]["head_sha"] == W and
            artifact["name"] == f"math-fleet-w08-finite-{W}-{run['run_attempt']}",
            "actual artifact identity mismatch")
    require(isinstance(artifact.get("digest"), str) and
            re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]), "missing artifact digest")
    archive = args.zip.read_bytes()
    require(len(archive) == artifact["size_in_bytes"] and
            sha(archive) == artifact["digest"][7:], "archive size/digest mismatch")
    payload = {}
    seen = set()
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        for info in z.infolist():
            name = safe_name(info.filename.rstrip("/") if info.is_dir() else info.filename)
            require(name not in seen, "duplicate normalized archive member")
            seen.add(name)
            mode = info.external_attr >> 16
            require(not stat.S_ISLNK(mode) and stat.S_IFMT(mode) in
                    (0, stat.S_IFREG, stat.S_IFDIR), "nonregular archive member")
        require(z.testzip() is None, "archive CRC failure")
        for info in z.infolist():
            if not info.is_dir():
                payload[info.filename] = z.read(info)
    require(REQUIRED <= set(payload), "missing required artifact payloads")
    require("adapter-error.json" not in payload, "adapter error exists in success archive")
    checksums = {}
    for line in payload["SHA256SUMS"].decode().splitlines():
        parts = line.split(maxsplit=1)
        require(len(parts) == 2 and re.fullmatch(r"[0-9a-f]{64}", parts[0]), "bad checksum line")
        name = safe_name(parts[1])
        require(name not in checksums and name in payload, "duplicate/missing checksum member")
        checksums[name] = parts[0]
        require(sha(payload[name]) == parts[0], "checksum mismatch: " + name)
    require(set(checksums) == set(payload) - {"SHA256SUMS"}, "incomplete checksum coverage")
    if "elan-init.sh" in payload:
        require(sha(payload["elan-init.sh"]) == ELAN_SCRIPT, "bootstrap script changed")
    require(sha(payload["bin/lake"]) == VERIFIER_HASHES["research/math-fleet/verifier/lake-log.py"],
            "actual forwarding logger changed")
    J = lambda name: read_json(payload[name])
    raw_request, source = payload["request.json"], payload["source.lean"]
    require(raw_request == args.request.read_bytes() and source == args.proof.read_bytes(),
            "actual source/request differs from frozen local bytes")
    for raw, prefix in ((source, "proof"), (raw_request, "request")):
        require(sha(raw) == expected[prefix + "_sha256"] and
                blob(raw) == expected[prefix + "_git_blob"], prefix + " hash/blob mismatch")
    request = J("request.json")
    pins = {"checker_repository": OWNER, "checker_commit": CHECKER,
            "formal_conjectures_repository": "google-deepmind/formal-conjectures",
            "formal_conjectures_commit": FC, "mathlib_commit": PACKAGES["mathlib"],
            "lean_toolchain": "leanprover/lean4:v4.33.1"}
    require(all(request.get(k) == v for k, v in pins.items()) and
            request["schema_version"] == 1 and request["purpose"] == "proof_verification" and
            request["source_repository"] == OWNER and request["source_commit"] == S and
            request["target_id"] == target and request["proof_path"] == f"proofs/{target}.lean" and
            request["proof_sha256"] == expected["proof_sha256"] and
            request["proof_git_blob"] == expected["proof_git_blob"], "request binding/pin mismatch")
    key_fields = {k: request[k] for k in (*pins, "proof_path", "proof_sha256")}
    key = sha(json.dumps(key_fields, sort_keys=True, separators=(",", ":")).encode())
    require(key == expected["verification_key"], "verification key mismatch")
    validation, provenance = J("validation.json"), J("provenance.json")
    require(validation["status"] == "validated" and validation["source_commit"] == S and
            validation["owner_workflow_commit"] == W and
            validation["request_sha256"] == expected["request_sha256"] and
            validation["request_git_blob"] == expected["request_git_blob"] and
            validation["parent_reduction_path"] == reduction and
            validation["parent_reduction_git_blob"] == reduction_blob and
            validation["upstream_verifier_commit_in_owner_repository"] == VERIFIER and
            validation["owner_driver_sha256"] == expected["owner_driver_sha256"] and
            validation["owner_workflow_sha256"] == expected["owner_workflow_sha256"],
            "actual adapter/source validation mismatch")
    require(provenance["request"] == request and provenance["workflow_commit"] == W and
            str(provenance["run_id"]) == str(run["id"]) and
            str(provenance["run_attempt"]) == str(run["run_attempt"]) and
            provenance["run_url"] == run_url and provenance["lean_num_threads"] == "1" and
            provenance["catalog_sha256"] == "ecb4877fc0a9c2e52f39d7cc76260a4a6370ce9fb2335839422d1422086a357f" and
            provenance["fc_manifest_sha256"] == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9" and
            provenance["checker_sha256"] == CHECKER_HASHES and
            provenance["verifier_files_sha256"] == VERIFIER_HASHES and
            provenance["verification_key"] == validation["verification_key"] == key,
            "actual provenance mismatch")
    environment = J("environment.json")
    versions = environment["versions"]
    require(environment["packages"] == PACKAGES and environment["elan_bootstrap_commit"] == ELAN and
            re.search(r"\bversion 4\.33\.1(?:[, )])", versions["lean"]) and
            LEAN_COMMIT in versions["lean"] and
            "Lean version 4.33.1" in versions["lake"] and
            "3cc76985a" in versions["elan"], "actual compiler/dependency pins mismatch")
    for name in ("lint-exit.json", "build-invocation.json", "proof-invocation.json", "checker-exit.json"):
        require(type(J(name).get("exit_code")) is int and J(name)["exit_code"] == 0,
                "nonzero or absent actual exit: " + name)
    build, proof = J("build-invocation.json"), J("proof-invocation.json")
    require(build["argv"][1:] == ["build", module] and len(proof["argv"]) == 4 and
            proof["argv"][1:3] == ["env", "lean"] and
            re.fullmatch(r"OMASubmission_[0-9]+\.lean", proof["argv"][3]) and
            build["argv"][0] == proof["argv"][0] and
            build["cwd"] == proof["cwd"] and build["cwd"].endswith("/fc") and
            build["lean_num_threads"] == proof["lean_num_threads"] == "1",
            "actual build/proof invocation mismatch")
    checker_argv = J("checker-exit.json")["argv"]
    require(len(checker_argv) == 4 and checker_argv[:3] ==
            ["bash", "tools/check.sh", request["proof_path"]] and
            checker_argv[3].endswith("/evidence/verdict.json"), "official command mismatch")
    lint, verdict, result = J("lint.json"), J("verdict.json"), J("result.json")
    require(lint["ok"] is True and lint["errors"] == [] and
            lint["type"] == "step" and lint["polarity"] == "proof" and
            lint["problem"] == target and lint["file"] == request["proof_path"] and
            lint["theorem"] == "OMA.solution" and lint["target"] == lean_target and
            lint["imports"] == module and lint["prerequisite"] == reduction and
            lint["needsReduction"] == target.rsplit(".H", 1)[0] and
            not lint.get("skipAxiomsOf"), "official exact-target lint mismatch")
    require(all(verdict.get(k) == v for k, v in lint.items()) and
            verdict["verdict"] == "accepted", "official verdict mismatch")
    guard = f"example : _root_.{lean_target} := _root_.OMA.solution"
    compiled = source + ("\n" + guard + "\n#print axioms OMA.solution\n").encode()
    require(payload["guard.lean"] == (guard + "\n").encode() and
            payload["compiled-submission.lean"] == compiled and
            proof["compiled_sha256"] == sha(compiled), "actual source/guard bytes mismatch")
    log = payload["proof.log"].decode()
    reports = list(re.finditer(r"^'OMA\.solution' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)[ \t]*$", log, re.M))
    require(len(reports) == 1 and "sorryAx" not in log and
            not re.search(r"(^|:)[0-9]+:[0-9]+: error", log, re.M), "bad actual proof/axiom log")
    axioms = sorted({a.strip() for a in (reports[0][1] or "").split(",") if a.strip()})
    audit = J("axioms.json")
    require(set(axioms) <= ALLOWED and audit["theorem"] == "OMA.solution" and
            audit["actual_report"] == reports[0].group(0) and
            audit["axioms"] == result["axioms"] == axioms, "transitive axiom audit mismatch")
    require(result["status"] == result["official_checker_verdict"] == "accepted" and
            result["checker_exit_code"] == 0 and result["guard_bytes_verified"] is True and
            result["verification_key"] == key and
            result["scope"] == provenance["scope"] == "fork_ci_verification" and
            result["upstream_acceptance_observed"] is False and
            provenance["upstream_acceptance_observed"] is False,
            "final acceptance/scope mismatch")
    record = {"status": "PASS_ACTUAL_OFFICIAL_ARTIFACT_AUDIT", "target_id": target,
              "repository": OWNER, "source_commit_S": S, "workflow_commit_W": W,
              "proof_sha256": expected["proof_sha256"], "proof_git_blob": expected["proof_git_blob"],
              "request_sha256": expected["request_sha256"], "verification_key": key,
              "run_id": run["id"], "run_attempt": run["run_attempt"], "job_id": job["id"],
              "artifact_id": artifact["id"], "artifact_sha256": sha(archive),
              "artifact_size": len(archive), "payload_files": len(payload),
              "checksum_files": len(checksums), "bootstrap_script_present": "elan-init.sh" in payload,
              "statement_guard": guard, "compiled_sha256": sha(compiled), "axioms": axioms,
              "checker_exit_code": 0, "proof_exit_code": 0, "catalogue_pr_accepted": False,
              "parent_conjecture_closed": False, "fresh_lean_run_performed": False,
              "metadata_authentication": "Controller-supplied authenticated GitHub run/job/artifact observations",
              "expected_json_sha256": sha(expected_raw),
              "auditor_sha256": sha(Path(__file__).read_bytes())}
    # Claim one new output directory atomically after every evidence check passes.
    args.out.mkdir(parents=True, exist_ok=False)
    for name, data in payload.items():
        dest = args.out / "hosted" / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    (args.out / "AUDIT.json").write_text(json.dumps(record, indent=2, sort_keys=True) + "\n")
    print(json.dumps(record, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, zipfile.BadZipFile) as error:
        raise SystemExit("AUDIT FAILED: " + str(error))
