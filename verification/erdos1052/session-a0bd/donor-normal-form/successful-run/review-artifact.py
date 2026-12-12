#!/usr/bin/env python3
"""Independent read-only authentication of the completed donor normal-form artifact.

Writes only frozen-control copies and final-review.json inside this review's owned
evidence paths. Does not run Lean, modify proof sources, or change Git refs.
"""
from pathlib import Path, PurePosixPath
import datetime
import hashlib
import json
import re
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
REVIEW = HERE.parent
ROOT = REVIEW.parents[3]
COMMIT = "0f40bd6e6a2b0c15372dfcf0f4400fad63e43acc"
RUN = 48903986155
JOB = 150401993736
ARTIFACT = 16584992788
DIGEST = "a6d48fe47ac7300a937c64706eba11437562874dee3d72ed721b44fd352e6e3d"
EXPECTED_SOURCES = {
    "DonorBalance5f75": "0c57695c323b035c7d08a3870b2ce3df4af3e52233613ca280c9a67fbd219a1d",
    "DonorDivisorA0bd": "4cfbd9fc1b93c152f9a4a7bd8a53175a86b648986dd948f869244d160cdc5819",
    "DonorPrimeUniquenessA0bd": "4f8c68bd1fa9238a76b644f393d883858f1cc2dfd9ee48669e800417bd999621",
    "OddPowerQuotientA0bd": "edb4be73958b76cf9b2bfd8e6a2460c616eb5a9f9449a9f6a0eb65de06055861",
    "DonorMultiplicityA0bd": "bde5ce248cabff8fff588831c2180625469858d9f3c6083608af0db7680e95c8",
    "DonorOrderA0bd": "ea92d4c7fd49d844e2a197092a96e33a7bb7c1ddef0ea372c6f6bb5c3952348e",
    "DonorCofactorA0bd": "80951203f03fdaa0049a05725736b5e269976cf90a67824edc77e973f3c45772",
    "DonorNormalFormA0bd": "8f6649eaca07e198effc31636bd5ad5f7b0b73419710fda4111ca4b25a519905",
}
EXPECTED_TYPES = [
    "DonorDivisorA0bd.divisor_dichotomy",
    "DonorDivisorA0bd.donor_not_two_mod_three",
    "DonorPrimeUniquenessA0bd.common_divisor_dvd_three",
    "DonorPrimeUniquenessA0bd.prime_indices_eq",
    "DonorPrimeUniquenessA0bd.exceptional_prime_divisor_unique",
    "OddPowerQuotientA0bd.odd_power_factor_sum",
    "OddPowerQuotientA0bd.odd_power_factor",
    "OddPowerQuotientA0bd.quotient_cast_of_dvd",
    "OddPowerQuotientA0bd.quotient_mod_of_dvd",
    "OddPowerQuotientA0bd.prime_two_mod_three",
    "DonorMultiplicityA0bd.exceptional_prime_square_not_dvd",
    "DonorOrderA0bd.order_eq_twice_prime",
    "DonorCofactorA0bd.cofactor_restriction",
    "DonorNormalFormA0bd.odd_exponent_normal_form",
]
EXPECTED_AXIOMS = ["DonorBalance5f75.exceptional_prime"] + EXPECTED_TYPES
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def frozen(path, commit=COMMIT):
    return subprocess.check_output(["git", "show", commit + ":" + path], cwd=ROOT)


def preserve(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, str(path)
    else:
        path.write_bytes(raw)


def main():
    run = json.loads((HERE / "raw-run.json").read_bytes())
    jobs = json.loads((HERE / "raw-jobs.json").read_bytes())
    artifacts = json.loads((HERE / "raw-artifacts.json").read_bytes())
    assert run["id"] == RUN and run["head_sha"] == COMMIT
    assert run["event"] == "push" and run["run_attempt"] == 1
    assert run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052"
    assert run["repository"]["full_name"] == "tharunekam/math-work"
    assert run["head_repository"]["full_name"] == "tharunekam/math-work"
    assert run["path"] == ".github/workflows/erdos1052-donor-a0bd.yml"
    assert run["status"] == "completed" and run["conclusion"] == "success"
    assert jobs["total_count"] == 1 and len(jobs["jobs"]) == 1
    job = jobs["jobs"][0]
    assert job["id"] == JOB and job["run_id"] == RUN
    assert job["head_sha"] == COMMIT and job["run_attempt"] == 1
    assert job["status"] == "completed" and job["conclusion"] == "success"
    assert all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"])
    step_names = {s["name"] for s in job["steps"]}
    assert {"Authenticate and install exact checker environment",
            "Compile exact sources and independently import their theorem types",
            "Preserve original sources, commands and receipts"} <= step_names
    assert artifacts["total_count"] == 1 and len(artifacts["artifacts"]) == 1
    artifact = artifacts["artifacts"][0]
    assert artifact["id"] == ARTIFACT and not artifact["expired"]
    assert artifact["size_in_bytes"] == 25116 and artifact["digest"] == "sha256:" + DIGEST
    assert artifact["name"] == "erdos1052-donor-a0bd-48903986155-1"
    assert artifact["workflow_run"]["id"] == RUN
    assert artifact["workflow_run"]["head_sha"] == COMMIT
    assert artifact["workflow_run"]["repository_id"] == run["repository"]["id"] == 1481102258

    raw_zip = (HERE / "artifact.zip").read_bytes()
    assert len(raw_zip) == 25116 and sha(raw_zip) == DIGEST
    z = zipfile.ZipFile(HERE / "artifact.zip")
    assert z.testzip() is None
    expected_members = {"cache.log", "commands.json", "evidence-commit.txt", "lean-version.txt",
                        "receipt.json", "package-pins.tsv", "request.json", "setup.exit", "setup.log"}
    for name in list(EXPECTED_SOURCES) + ["fresh-import-type-and-axiom-audit"]:
        expected_members |= {name + ".stdout", name + ".stderr"}
    expected_members |= {"sources/" + name + ".lean" for name in list(EXPECTED_SOURCES) + ["DonorAuditA0bd"]}
    assert len(z.namelist()) == len(set(z.namelist())) == 36
    assert set(z.namelist()) == expected_members
    members = []
    for info in z.infolist():
        assert not PurePosixPath(info.filename).is_absolute()
        assert ".." not in PurePosixPath(info.filename).parts
        data = z.read(info.filename)
        assert data == (HERE / "artifact" / info.filename).read_bytes()
        members.append({"path": info.filename, "bytes": len(data), "sha256": sha(data), "crc32": f"{info.CRC:08x}"})
    request_bytes = z.read("request.json")
    request = json.loads(request_bytes)
    receipt = json.loads(z.read("receipt.json"))
    commands = json.loads(z.read("commands.json"))
    assert request_bytes == frozen("verification/erdos1052/session-a0bd/donor/request.json")
    assert sha(request_bytes) == "f9028729cf5bf8a0e42882aae9a076388f6a30c06021070e1eed711ade03bd39"
    assert receipt["request_sha256"] == sha(request_bytes)
    assert receipt["evidence_commit"] == COMMIT == z.read("evidence-commit.txt").decode().strip()
    assert request["claim_commit"] == "bd2ab0ee253156ca62ee0212fb896d971adc5cbe"
    subprocess.run(["git", "merge-base", "--is-ancestor", request["claim_commit"], COMMIT], cwd=ROOT, check=True)
    assert request["formal_commit"] == receipt["formal_commit"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    assert request["mathlib_commit"] == receipt["mathlib_commit"] == "0df444a360eaa60ab8c11dca51a86af692955474"
    assert request["lean_toolchain"] == "leanprover/lean4:v4.33.1"
    assert request["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    version = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
    assert receipt["lean_version"] == z.read("lean-version.txt").decode().strip() == version
    assert z.read("setup.exit").strip() == b"0"

    source_records = []
    assert [x["module"] for x in request["modules"]] == list(EXPECTED_SOURCES)
    assert len(receipt["sources"]) == 8
    imports = {}
    for entry, recorded in zip(request["modules"], receipt["sources"]):
        module = entry["module"]
        data = z.read("sources/" + module + ".lean")
        assert entry["path"] == "lemmas/" + module + ".lean"
        assert sha(data) == entry["sha256"] == EXPECTED_SOURCES[module]
        assert blob(data) == entry["git_blob"]
        assert data == frozen(entry["path"])
        assert data == (ROOT / entry["path"]).read_bytes()
        assert all(recorded[k] == v for k, v in entry.items()) and recorded["bytes"] == len(data)
        assert re.fullmatch(r"[0-9a-f]{64}", recorded["olean_sha256"])
        forbidden = re.findall(r"\b(?:sorry|admit|axiom|unsafe|native_decide|skipKernelTC|sorryAx)\b", data.decode())
        assert not forbidden
        imports[module] = re.findall(r"^import\s+(\S+)", data.decode(), re.M)
        earlier = list(EXPECTED_SOURCES)[:list(EXPECTED_SOURCES).index(module)]
        assert all(imp.startswith(("Mathlib.", "Init.")) or imp in earlier for imp in imports[module])
        source_records.append({**entry, "bytes": len(data), "recomputed_git_blob": blob(data),
                               "matches_frozen_git_source": True, "matches_current_local_source": True,
                               "imports": imports[module], "forbidden_source_tokens": [],
                               "reported_olean_sha256": recorded["olean_sha256"],
                               "object_bytes_archived": False})

    assert commands == receipt["commands"] and len(commands) == 9
    cwd = "/home/runner/work/math-work/math-work/formal"
    log = (HERE / "job.log").read_text()
    command_log_records = []
    for line in log.splitlines():
        m = re.search(r"\{\"label\":.*\}$", line)
        if m:
            d = json.loads(m.group())
            if "argv" in d:
                command_log_records.append(d)
    assert command_log_records == commands
    for i, rec in enumerate(commands):
        module = list(EXPECTED_SOURCES)[i] if i < 8 else None
        label = module or "fresh-import-type-and-axiom-audit"
        expected_argv = ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--json"]
        expected_argv += ["-o", cwd + "/.lake/build/lib/lean/" + module + ".olean", module + ".lean"] if module else ["DonorAuditA0bd.lean"]
        assert rec["label"] == label and rec["argv"] == expected_argv
        assert rec["cwd"] == cwd and rec["exit_code"] == 0
        assert isinstance(rec["elapsed_seconds"], (float, int)) and rec["elapsed_seconds"] >= 0
        out, err = z.read(label + ".stdout"), z.read(label + ".stderr")
        assert sha(out) == rec["stdout_sha256"] and sha(err) == rec["stderr_sha256"]
        assert err == b""
        if module:
            assert out == b""

    audit_bytes = z.read("sources/DonorAuditA0bd.lean")
    assert sha(audit_bytes) == request["type_audit"]["sha256"] == "7cb9cce6ab18701586cae0c44afa5362cf4ab16915a304126928646f6df00540"
    assert audit_bytes == frozen(request["type_audit"]["path"])
    audit_source = audit_bytes.decode()
    assert re.findall(r"^import\s+(\S+)", audit_source, re.M) == ["DonorNormalFormA0bd"]
    assert len(re.findall(r"^example\b", audit_source, re.M)) == 14
    assert re.findall(r"^#check\s+@(\S+)", audit_source, re.M) == EXPECTED_TYPES
    assert re.findall(r"^#print axioms\s+(\S+)", audit_source, re.M) == EXPECTED_AXIOMS
    applications = re.findall(r"\n  ((?:Donor|OddPowerQuotient)[A-Za-z0-9_]*\.[A-Za-z0-9_]+)\b", audit_source)
    assert applications == EXPECTED_TYPES
    assert request["audits"] == EXPECTED_AXIOMS
    audit_msgs = [json.loads(line) for line in z.read("fresh-import-type-and-axiom-audit.stdout").decode().splitlines() if line.strip()]
    assert len(audit_msgs) == 29 and all(m["severity"] == "information" for m in audit_msgs)
    checked_types, axioms = {}, {}
    for msg in audit_msgs:
        data = msg["data"]
        if data.startswith("@"):
            name = data[1:].split(" : ", 1)[0]
            assert name not in checked_types and " : " in data
            checked_types[name] = data
        else:
            m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", data)
            assert m is not None
            name = m.group(1)
            assert name not in axioms
            axioms[name] = sorted(x.strip() for x in m.group(2).split(",") if x.strip())
            assert set(axioms[name]) == ALLOWED
    assert list(checked_types) == EXPECTED_TYPES and list(axioms) == EXPECTED_AXIOMS
    assert axioms == receipt["axioms"]
    assert receipt["all_commands_exit_zero"] is True and receipt["success"] is True
    assert receipt["warnings"] == [] and receipt["official_stock_verdict"] is None
    assert receipt["independent_leanchecker_run"] is False
    assert not any("leanchecker" in c["argv"] for c in commands)

    controls = []
    for path in ["verification/erdos1052/session-a0bd/donor/request.json",
                 "verification/erdos1052/session-a0bd/donor/check.py",
                 ".github/workflows/erdos1052-donor-a0bd.yml", request["type_audit"]["path"]]:
        data = frozen(path)
        assert data == (ROOT / path).read_bytes()
        name = "frozen-controls/" + Path(path).name
        preserve(HERE / name, data)
        controls.append({"path": path, "archive_path": name, "bytes": len(data), "sha256": sha(data), "git_blob": blob(data)})
    manifest = subprocess.check_output(["git", "cat-file", "blob", "fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6"], cwd=ROOT)
    assert sha(manifest) == "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
    package_pins = [line.split("\t") for line in z.read("package-pins.tsv").decode().splitlines()]
    assert package_pins == [[p["name"], p["rev"]] for p in json.loads(manifest)["packages"]]
    preserve(HERE / "frozen-controls/formal-lake-manifest.json", manifest)
    setup = z.read("setup.log").decode()
    assert "formal/lake-manifest.json: OK" in setup
    assert "evidence/cleanup/issue84-divisor-density-proof-review/checker/elan-init.sh: OK" in setup
    assert version in setup

    failed_zip = REVIEW / "first-run/artifact.zip"
    old_zip_bytes = failed_zip.read_bytes()
    assert len(old_zip_bytes) == 20628 and sha(old_zip_bytes) == "380e71ac641d0f915cda3e55f5df26903bf9d1b1352fd67044d416a1525d8234"
    oldz = zipfile.ZipFile(failed_zip)
    assert oldz.testzip() is None
    old_assembly = oldz.read("sources/DonorNormalFormA0bd.lean")
    new_assembly = z.read("sources/DonorNormalFormA0bd.lean")
    assert old_assembly.count(b"push_neg at hall") == 1
    assert old_assembly.replace(b"push_neg at hall", b"push Not at hall") == new_assembly
    for module in list(EXPECTED_SOURCES)[:-1]:
        assert oldz.read("sources/" + module + ".lean") == z.read("sources/" + module + ".lean")
    previous_commit = "d3b059a8739533f8e7d0259c6c608c6fed64725e"
    for path in ["verification/erdos1052/session-a0bd/donor/check.py", ".github/workflows/erdos1052-donor-a0bd.yml", request["type_audit"]["path"]]:
        assert frozen(path, previous_commit) == frozen(path)

    raw_records = []
    for name, url in [
        ("raw-run.json", f"https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}"),
        ("raw-jobs.json", f"https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}/jobs?filter=all&per_page=100"),
        ("raw-artifacts.json", f"https://api.github.com/repos/tharunekam/math-work/actions/runs/{RUN}/artifacts"),
        ("job.log", f"https://api.github.com/repos/tharunekam/math-work/actions/jobs/{JOB}/logs")]:
        data = (HERE / name).read_bytes()
        raw_records.append({"path": name, "source_url": url, "bytes": len(data), "sha256": sha(data)})
    review = {
        "schema": "oma-independent-donor-normal-form-artifact-authentication/v1",
        "session_id": "sess-20261211-2244-a0bd", "reviewer": "/root/audit_swarm",
        "reviewed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "status": "PASS_STRICT_COMPILATION_EXACT_TYPES_STANDARD_AXIOMS",
        "scope": "donor_fixed_half_order_normal_form_a0bd; support result only",
        "evidence_commit": COMMIT, "claim_commit": request["claim_commit"],
        "github": {"run_id": RUN, "job_id": JOB, "attempt": 1, "run_conclusion": "success", "job_conclusion": "success",
                   "completed_at": job["completed_at"], "metadata": raw_records,
                   "job_metadata_source": "Unprojected jobs REST response, retaining head_sha and run_attempt",
                   "all_recorded_steps_succeeded": True},
        "artifact": {"id": ARTIFACT, "name": artifact["name"], "bytes": 25116, "sha256": DIGEST,
                     "matches_github_artifact_digest": True, "zip_crc_check": "passed", "member_count": 36,
                     "exact_expected_member_set": True, "duplicate_or_unsafe_members": [], "members": members},
        "source_authentication": {"request_sha256": sha(request_bytes), "frozen_git_control_files": controls,
                                  "eight_full_sources_match_git_request_receipt_and_current_local": True,
                                  "sources": source_records, "placeholder_or_custom_axiom_tokens": []},
        "runtime": {"formal_conjectures": request["formal_commit"], "mathlib": request["mathlib_commit"],
                    "lean_toolchain": request["lean_toolchain"], "lean_version": version,
                    "formal_manifest_blob": "fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6",
                    "formal_manifest_sha256": sha(manifest), "setup_exit": 0,
                    "all_nine_package_pins_match_original_manifest": True, "package_pins": package_pins},
        "compilation": {"command_count": 9, "strict_module_compiles": 8, "fresh_import_audits": 1,
                        "all_exit_zero": True, "all_exact_argv_match": True, "all_18_stream_hashes_recomputed": True,
                        "all_eight_module_stdout_and_stderr_empty": True, "audit_stderr_empty": True,
                        "job_log_command_records_equal_archived_commands": True, "commands": commands},
        "expected_type_audit": {"source_sha256": sha(audit_bytes), "independently_restated_examples": 14,
                                "check_commands": 14, "actual_type_messages": 14,
                                "actual_named_axiom_messages": 15, "total_json_messages": 29,
                                "all_message_severities_information": True,
                                "expected_names": EXPECTED_TYPES, "printed_types": checked_types,
                                "named_axioms": axioms, "allowed_axioms": sorted(ALLOWED),
                                "all_expected_example_applications_present": True,
                                "type_source_matches_frozen_original_audit": True},
        "proof_review": {
            "full_original_balance_retained": True,
            "extra_hypotheses_added": [],
            "normal_form": "Let d=orderOf(2:ZMod q)/2. Under Odd a, prime q!=3, arbitrary finite prime support S and the exact original balance, either every divisor of a is1 mod6, or d is prime5 mod6 with order2d and a=d*m, m odd, d not dividing m, and every divisor of m1 mod6.",
            "degenerate_cases": "No new q!=2, j>0, support nonemptiness or support-size hypothesis. The order helper derives q!=2 from its divisibility premise. Empty support and a=1 remain covered by the original balance types.",
            "reasoning": ["The order proof excludes orders p and2 and tests the two possible prime divisors of2p.",
                          "The cofactor proof uses square exclusion once, then the exact coprime-index common-divisor lemma to eliminate all5mod6 divisors.",
                          "The assembly chooses a2mod3 prime from a5mod6 divisor, proves it divides the odd exponent, identifies it with the fixed half-order, and applies the cofactor theorem."],
            "credits_preserved": "Original5f75 balance,6070 residue helper, earlier attributed R4 quotient proof, and all a0bd prerequisite sources remain byte-identical."},
        "repair_authentication": {"original_run": 48903246453, "original_job": 150399423936,
                                  "original_source": previous_commit, "original_artifact_id": 16585505353,
                                  "original_zip_bytes": 20628, "original_zip_sha256": sha(old_zip_bytes),
                                  "sole_proof_change": {"before": "push_neg at hall", "after": "push Not at hall"},
                                  "other_seven_sources_unchanged": True, "type_audit_checker_workflow_unchanged": True,
                                  "first_run_and_existing_reviews_preserved": True},
        "limitations": {"independent_leanchecker_run": False, "object_bytes_archived": False,
                        "object_hashes": "Eight olean hashes are reported by the authenticated driver; unavailable object bytes were not independently rehashed.",
                        "local_lean_execution_performed_by_reviewer": False, "official_stock_verdict": None,
                        "registered_parent_proved": False, "erdos1052_root_proved": False,
                        "remaining_scope": "Unbounded support/cofactor growth, even exponents, and q=3 remain open."},
        "blockers": [],
        "review_script_sha256": sha(Path(__file__).read_bytes()),
    }
    output = REVIEW / "final-review.json"
    output.write_text(json.dumps(review, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"status": review["status"], "path": str(output), "bytes": output.stat().st_size,
                      "sha256": sha(output.read_bytes()), "artifact_sha256": DIGEST,
                      "sources": 8, "commands": 9, "expected_types": 14, "axioms": 15,
                      "independent_leanchecker_run": False, "blockers": []}, indent=2))


if __name__ == "__main__":
    main()
