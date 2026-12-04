#!/usr/bin/env python3
"""Verify saved, genuine run 47236905932 evidence; never run Lean or use network."""
import hashlib
import json
import re
import sys
import zipfile
from pathlib import Path, PurePosixPath

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
ART = ROOT / "artifact"
BASE = ROOT.parent / "mo341854-equivalence-closure"
RUN = 47236905932
JOB = 144718240024
ARTIFACT = 15789845755
HEAD = "0a88287c7c49858c173045139c7d2880c020b06e"
SUBMISSION = "67a0d8a2ad041598284671e9e815b16821185c24"
CHECKER = "f821b6aec5d23c700cd82c18e23908f4a8f1167e"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PROOF = "dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c"
BLOB = "27be221169753ea9af86f3c5033851d19e3ec38a"
ZIP_SHA = "3d527cc44058da5499979ecc0adc91db54a23ab9485e00ef83cc4751c35c6cb6"
AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
checks = []


def need(condition, name):
    if not condition:
        raise ValueError(name)
    checks.append(name)


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record(path, label=None):
    return {"path": label or path.relative_to(ROOT).as_posix(),
            "bytes": path.stat().st_size, "sha256": sha(path)}


def indexed(rows):
    result = {row["path"]: row for row in rows}
    need(len(result) == len(rows), "unique record paths")
    return result


run, jobs, artifacts = [read(ROOT / f"{n}.json") for n in ("run", "jobs", "artifacts")]
acquisition = read(ROOT / "acquisition.json")
for row in acquisition["files"]:
    need(record(ROOT / row["path"]) == row, "acquisition bytes: " + row["path"])
need(run["id"] == RUN and run["repository"]["full_name"] == "tharunekam/math-work"
     and run["head_sha"] == HEAD and run["head_branch"] == "research/math-fleet/w11"
     and run["path"] == ".github/workflows/w11-official-check.yml"
     and run["name"] == "W11 exact official proof check" and run["event"] == "push"
     and run["run_attempt"] == 1 and run["status"] == "completed"
     and run["conclusion"] == "success", "exact successful run identity")
need(jobs["total_count"] == len(jobs["jobs"]) == 1, "exact job inventory")
job = jobs["jobs"][0]
need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == 1
     and job["head_sha"] == HEAD and job["head_branch"] == run["head_branch"]
     and job["workflow_name"] == run["name"] and job["name"] == "verify"
     and job["status"] == "completed" and job["conclusion"] == "success",
     "exact successful job identity")
need(len(job["steps"]) == 12 and all(s["status"] == "completed" and
     s["conclusion"] == "success" for s in job["steps"]), "12 successful returned job steps")
need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1, "exact artifact inventory")
artifact = artifacts["artifacts"][0]
zip_path = ROOT / "mo341854-w11-47236905932.zip"
need(artifact["id"] == ARTIFACT and artifact["name"] == f"w11-official-check-{HEAD}-1"
     and artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD
     and artifact["workflow_run"]["head_branch"] == run["head_branch"]
     and artifact["expired"] is False and artifact["size_in_bytes"] == zip_path.stat().st_size == 39358
     and artifact["digest"] == "sha256:" + sha(zip_path) == "sha256:" + ZIP_SHA,
     "exact artifact identity, size and GitHub digest")
with zipfile.ZipFile(zip_path) as z:
    names = z.namelist()
    need(len(names) == len(set(names)) == 36 and z.testzip() is None, "36 unique ZIP members and CRCs")
    need(all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts
             and not n.endswith("/") for n in names), "safe ZIP member names")
    sums = {}
    for line in z.read("SHA256SUMS").decode("ascii").splitlines():
        digest, name = line.split("  ", 1)
        need(name not in sums and re.fullmatch(r"[0-9a-f]{64}", digest), "valid unique checksum: " + name)
        sums[name] = digest
    need(set(sums) == set(names) - {"SHA256SUMS"}, "complete 35-member checksum coverage")
    for name in names:
        body = z.read(name)
        need(body == (ART / name).read_bytes(), "extracted bytes match ZIP: " + name)
        if name in sums:
            need(hashlib.sha256(body).hexdigest() == sums[name], "member checksum: " + name)

request, result, verdict = [read(ART / f"{n}.json") for n in ("request", "result", "verdict")]
need(request["schema_version"] == 2 and request["target_id"] == "mo-341854"
     and request["checker_commit"] == CHECKER
     and request["checker_repository"] == "lefttosolve2/open-math-agents"
     and request["formal_commit"] == FORMAL
     and request["formal_repository"] == "google-deepmind/formal-conjectures"
     and request["proof_sha256"] == PROOF, "exact request proof/checker/runtime pins")
publication = request["publication"]
need(publication["head_commit"] == SUBMISSION and publication["source_sha256"] == PROOF
     and publication["source_path"] == "proofs/mo-341854.lean"
     and publication["pull_request"] == 177886
     and all(publication[k] is False for k in ("new_claim", "new_pull_request", "upstream_merged")),
     "existing publication head and proof binding")
before = indexed(read(ART / "inputs-before.json"))
after = indexed(read(ART / "staged-inputs-after.json"))
need(len(request["inputs"]) == len(before) == len(after) == 2, "proof/statement input inventory")
for row in request["inputs"]:
    body = (ART / row["input_path"]).read_bytes()
    observed = {"bytes": len(body), "sha256": hashlib.sha256(body).hexdigest(),
                "git_blob": hashlib.sha1(b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest()}
    need(all(row[k] == v for k, v in observed.items()), "actual archived input identity: " + row["path"])
    need(before[row["input_path"]] == dict(observed, path=row["input_path"])
         and after[row["path"]] == dict(observed, path=row["path"]),
         "before/after staged input identity: " + row["path"])
need(after["proofs/mo-341854.lean"]["sha256"] == PROOF
     and after["proofs/mo-341854.lean"]["git_blob"] == BLOB, "exact requested proof bytes")
tree = read(ROOT / "submission-tree.json")
need(tree["exit_code"] == 0 and tree["network_used"] is False
     and tree["command"] == ["git", "--no-lazy-fetch", "--git-dir=resume-w10/oma.git",
                             "ls-tree", SUBMISSION, "--", "proofs/mo-341854.lean"]
     and tree["stdout"] == f"100644 blob {BLOB}\tproofs/mo-341854.lean\n"
     and tree["stderr"] == "", "local saved submission tree binds exact proof blob")
need(result["official_checked"] is True and result["status"] == "official_checked"
     and result["official_verdict"] == "accepted" and result["official_checker_exit_code"] == 0
     and result["github_run_id"] == str(RUN) and result["github_run_attempt"] == "1"
     and result["evidence_commit"] == result["github_sha"] == HEAD
     and result["checker_commit"] == CHECKER and result["formal_commit"] == FORMAL
     and result["proof_sha256"] == PROOF and result["target_id"] == "mo-341854"
     and result["verdict_sha256"] == sha(ART / "verdict.json")
     and result["axioms"] == AXIOMS and result["upstream_merged"] is False,
     "accepted result cross-file identity")
need(verdict["verdict"] == "accepted"
     and verdict["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
     and all(verdict[k] == v for k, v in request["expected_lint"].items()), "raw accepted verdict identity")
need(re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}\n'OMA\.solution' depends on axioms: "
                  r"\[propext, Classical\.choice, Quot\.sound\]", verdict["log"]) is not None,
     "raw nonce-bound exact axiom report")
invocation = read(ART / "official-check.invocation.json")
need(invocation["argv"] == ["bash", "tools/check.sh", "proofs/mo-341854.lean",
     "/home/runner/work/math-work/math-work/results/verdict.json"]
     and invocation["cwd"] == "/home/runner/work/math-work/math-work/checker"
     and invocation["exit_code"] == 0 and invocation["timed_out"] is False
     and invocation["elapsed_seconds"] == 22.674, "actual official-check invocation")
need(read(ART / "lint.stdout.log") == request["expected_lint"]
     and read(ART / "lint.invocation.json")["exit_code"] == 0, "exact successful lint identity")
runtime = read(ART / "runtime-before.json")
need((ART / "runtime-before.json").read_bytes() == (ART / "runtime-after.json").read_bytes()
     and runtime["formal_commit"] == FORMAL
     and runtime["lake_manifest_sha256"] == request["runtime"]["lake_manifest_sha256"]
     and runtime["packages"] == request["runtime"]["packages"] and len(runtime["packages"]) == 9,
     "unchanged runtime and all nine pinned package HEADs")
compiler = read(ART / "compiler.json")
need(request["runtime"]["lean_toolchain"] == "leanprover/lean4:v4.33.1"
     and compiler["version"] == "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "
         + request["runtime"]["lean_compiler_commit"] + ", Release)"
     and compiler["version"] == (ART / "lean-version.stdout.log").read_text().strip()
     and read(ART / "lean-version.invocation.json")["exit_code"] == 0
     and re.fullmatch(r"[0-9a-f]{64}", compiler["sha256"]), "actual recorded compiler identity")
checker_rows = indexed(read(ART / "checker-before.json"))
need((ART / "checker-before.json").read_bytes() == (ART / "checker-after.json").read_bytes()
     and len(checker_rows) == 11
     and {p: r["git_blob"] for p, r in checker_rows.items()}
         == {r["path"]: r["git_blob"] for r in request["trusted_checker_files"]},
     "all eleven pinned checker inputs unchanged")
baseline_inputs = BASE / "prior-accepted/checker-inputs.json"
baseline_pins = BASE / "prior-accepted/dependency-pins.json"
comparison_path = BASE / "input-equivalence.json"
need(sha(baseline_inputs) == "57714addb6c7c3416ad23f33fadbc391af2ad4eb972a1a704fb327f5608a0796"
     and sha(baseline_pins) == "45d8dfdbc064a7e1ca190d7274e8d818c6be503b0e59609f5d4cfdb2f6643253"
     and sha(comparison_path) == "a250220072480e4fb3b4818a1d6c1ab025a4f1185da25ce35dc8738d3eb03fde",
     "exact authenticated prior comparison records")
baseline = indexed(read(baseline_inputs)["official_sources"])
pins = read(baseline_pins)
comparison = read(comparison_path)
compared = indexed(comparison["rows"])
relevant = dict(checker_rows, **{"statements/mo-341854.lean": after["statements/mo-341854.lean"]})
need(all(row == baseline[p] for p, row in relevant.items()), "twelve relevant original input records match")
need(all(compared[p]["git_blob_at_compared_pin"] == row["git_blob"]
     and compared[p]["old_accepted_sha256_from_prior_receipt"] == row["sha256"]
     for p, row in relevant.items()) and comparison["compared_checker"]
     == "45583739b5a48476aafa12295eb4ffdca4394523", "twelve relevant recorded inputs also match 455837 comparison")
need(pins["formal_conjectures_revision"] == FORMAL
     and pins["lake_manifest_sha256"] == runtime["lake_manifest_sha256"]
     and pins["lean_toolchain"] == request["runtime"]["lean_toolchain"]
     and {r["name"]: r["revision"] for r in pins["packages"]} == runtime["packages"],
     "hosted runtime pins match authenticated original baseline")
log = (ROOT / "job.log").read_text(encoding="utf-8-sig")
messages = [line.split(" ", 1)[1] for line in log.splitlines() if re.match(r"^2026-12-04T[^ ]+Z ", line)]
logged_results = [json.loads(m) for m in messages if m.startswith('{"axioms":')]
need(logged_results == [result], "unique timestamped job result equals artifact result")
need(all(commit in messages for commit in (HEAD, CHECKER, FORMAL))
     and request["packet_path"] + "/verify.py" in log
     and "SHA256 digest of uploaded artifact zip is " + ZIP_SHA in messages
     and any(f"Artifact ID {ARTIFACT}" in m for m in messages),
     "actual checkout, driver execution and artifact digest in job log")

report = {
    "schema_version": 1,
    "status": "VERIFIED_OBSERVED_OFFICIAL_ACCEPTANCE_AT_PINNED_CHECKER",
    "kind": "independent_recovery_review_of_existing_hosted_run",
    "observed_at": acquisition["observed_at"],
    "repository": "tharunekam/math-work", "run_id": RUN, "job_id": JOB,
    "artifact_id": ARTIFACT, "run_url": run["html_url"],
    "run_attempt": 1, "evidence_commit": HEAD, "submission_head": SUBMISSION,
    "proof_sha256": PROOF, "proof_git_blob": BLOB,
    "checker_commit_actually_executed": CHECKER, "formal_commit": FORMAL,
    "verdict_sha256": sha(ART / "verdict.json"), "verdict": "accepted", "axioms": AXIOMS,
    "official_check_elapsed_seconds": invocation["elapsed_seconds"],
    "artifact_zip_sha256": ZIP_SHA, "artifact_bytes": zip_path.stat().st_size,
    "archive_members": 36, "member_checksums_verified": 35,
    "runtime": dict(runtime, compiler=compiler),
    "twelve_relevant_checker_and_statement_inputs_match_original_manifest": True,
    "recorded_input_comparison_commit": comparison["compared_checker"],
    "source_review": {
        "reviewer": "/root/projection_cnf_bridge",
        "driver": record(ART / "verify.py"), "workflow": record(ART / "workflow.yml"),
        "basis": "Read complete archived driver and workflow; their run identity, pins, invocation and success result agree with the actual job log.",
        "observations": [
            "Driver gates acceptance on exact evidence/checker/formal Git heads, trusted input blobs and runtime pins before and after the check.",
            "Driver invokes the original tools/check.sh, requires exit zero and accepted raw verdict, and checks exact lint identity plus nonce-bound allowed axioms.",
            "Workflow checks out immutable evidence/checker/formal revisions, validates installer SHA, installs pinned Lean and uploads the original verdict and evidence.",
            "Archived lakefile diff is the official OMAStatements library addition; it is preserved rather than described as an entirely unchanged formal worktree."
        ],
        "separate_immutable_repository_source_fetch_performed": False
    },
    "qualifications": [
        "This review recovered an existing completed run; no new Lean, official checker, or runtime execution occurred locally.",
        "The observed official execution used checker f821b6aec5d23c700cd82c18e23908f4a8f1167e. The separate 45583739b5a48476aafa12295eb4ffdca4394523 claim is recorded-input equivalence, not an official execution at that commit.",
        "Hosted runtime records show actual package HEAD and compiler checks. This reviewer did not redownload packages or authenticate the compiler binary against an independent release digest; its SHA256 is an observed runtime record.",
        "Decoded connector job-log text was reencoded as UTF-8 preserving the returned BOM/newlines. The artifact ZIP has an independently matched GitHub-advertised SHA256.",
        "No present canonical-main state, PR merge, new target claim, or publication-owner change is asserted. Canonical owner474 remains responsible."
    ],
    "new_official_checker_execution": False, "canonical_repository_network_reads": False,
    "remote_mutations": False, "service_backoff_observed": False,
    "checks_passed": len(checks), "checks": checks,
    "external_local_basis": [record(p, "../mo341854-equivalence-closure/" + p.relative_to(BASE).as_posix())
                             for p in (baseline_inputs, baseline_pins, comparison_path)],
    "evidence_files": [record(p) for p in sorted(ROOT.rglob("*")) if p.is_file()
                       and p.name not in {"VERIFIED.json", "MANIFEST.json", "README.md"}]
}
output = json.dumps(report, indent=2, sort_keys=True) + "\n"
(ROOT / "VERIFIED.json").write_text(output, encoding="utf-8")
print(json.dumps({"status": report["status"], "checks_passed": len(checks),
                  "report": record(ROOT / "VERIFIED.json")}, sort_keys=True))
