#!/usr/bin/env python3
"""Read-only authentication of the actual failed peer authentication receipt.

Reads the small output ZIP and exact Git control bytes. Never executes code from
an archive, downloads the original large ZIP, or invokes Lean or a checker.
"""
import base64
import gzip
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent.parent
REPO = WORKSPACE / "math-work"
ARCHIVE = HERE.parent / "peer-full-auth/49250930116/receipt.zip"
HEAD = "736b639e7d7fbfc13320cf11efbc5006498504a5"
BASE = "verification/e107-reduced-9538/session-1754/root-group-gate/artifact-auth-v2/"
WORKFLOW = ".github/workflows/e107-root-group-artifact-auth-1754.yml"
RUN, JOB, WORKFLOW_ID, ARTIFACT = 49250930116, 151520506386, 453251934, 16732478738
ZIP_SHA = "a2437ce1495df241c677bf2b3e983bab50d6d7fc044315483f7068a0b4ae6426"
PROOF_RUN, PROOF_JOB = 49248379289, 151511960620
PROOF_HEAD = "6e3d55980085991e7a32fd478e690f8e9ffee5ed"
FULL = {"id": 16732672604, "bytes": 559709559,
        "sha256": "6883ad2d0b7a3cc61f8dfd761fd98829ddcce4e833e601578514c2fb78b43b0d",
        "name": "e107-root-group-full-1754-49248379289-1"}
ROWS = []


def need(ok, label):
    if not ok:
        raise ValueError(label)
    ROWS.append(label)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def parse(data):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError("Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(data, object_pairs_hook=pairs)


def git(path):
    result = subprocess.run(["git", "-C", str(REPO), "show", HEAD + ":" + path],
                            capture_output=True, timeout=120, check=True)
    need(result.stderr == b"", "Immutable Git read has no diagnostic: " + path)
    return result.stdout


run = parse((HERE / "run.json").read_bytes())
jobs = parse((HERE / "jobs.json").read_bytes())
artifacts = parse((HERE / "artifacts.json").read_bytes())
need(run["id"] == RUN and run["head_sha"] == HEAD and run["run_attempt"] == 1
     and run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW
     and run["repository"]["full_name"] == "tharunekam/math-work"
     and run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "failure",
     "Actual authentication run is the exact terminal failure")
need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Complete sole-job inventory")
job = jobs["jobs"][0]
need(job["id"] == JOB and job["run_id"] == RUN and job["head_sha"] == HEAD
     and job["run_attempt"] == 1 and job["status"] == "completed"
     and job["conclusion"] == "failure" and job["name"] == "authenticate-original",
     "Actual authentication job identity and failure")
steps = {s["name"]: s for s in job["steps"]}
need(steps["Authenticate the actual existing native artifact with Python only"]["conclusion"] == "failure"
     and steps["Preserve actual authentication output and executing workflow"]["conclusion"] == "success"
     and steps["Retain complete authentication reports and textual evidence"]["conclusion"] == "success",
     "Actual failing authentication and successful evidence retention steps")
need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1, "Complete sole-artifact inventory")
artifact = artifacts["artifacts"][0]
need(artifact["id"] == ARTIFACT and artifact["name"] == f"e107-root-artifact-auth-1754-proof49248379289-{RUN}-1"
     and artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD
     and artifact["expired"] is False and artifact["size_in_bytes"] == 383209
     and artifact["digest"] == "sha256:" + ZIP_SHA, "Exact small output artifact API binding")
archive_bytes = ARCHIVE.read_bytes()
need(len(archive_bytes) == 383209 and hashlib.sha256(archive_bytes).hexdigest() == ZIP_SHA,
     "Complete small output ZIP size and API SHA256")

with zipfile.ZipFile(ARCHIVE) as archive:
    infos = archive.infolist()
    names = [i.filename for i in infos]
    need(len(names) == len(set(names)) == 68, "Exact unique 68-member ZIP inventory")
    for info in infos:
        path = PurePosixPath(info.filename)
        need(not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename
             and "\0" not in info.filename and str(path) == info.filename and not info.is_dir()
             and not stat.S_ISLNK(info.external_attr >> 16), "Safe regular ZIP member: " + info.filename)
    need(archive.testzip() is None, "Every small ZIP payload CRC passes")
    packet = {name: archive.read(name) for name in names}

host = parse(packet["hosted-authentication.json"])
request = parse(packet["executed-controls/request.json"])
command = parse(packet["reader-command.json"])
audit = parse(packet["independent-audit.json"])
for name in ["request.json", "hosted-run.py", "audit_artifact.py", "workflow.yml"]:
    raw = packet["executed-controls/" + name]
    need(raw == git(BASE + name), "Executed control equals exact Git blob: " + name)
    need(identity(raw) == host["controls"][name], "Host control identity matches actual bytes: " + name)
workflow = git(WORKFLOW)
need(packet["context/executed-workflow.yml"] == packet["executed-controls/workflow.yml"] == workflow,
     "Executing workflow equals its exact committed template")
need(request["enabled"] is True and request["artifact"] == host["artifact"] == FULL,
     "Enabled peer request and host bind the exact original full artifact")
need({k: request["reader"][k] for k in ["bytes", "sha256", "git_blob"]} == audit["reader"]
     == identity(packet["executed-controls/audit_artifact.py"]), "Exact frozen reader byte identity")
context = host["authentication_run"]
need(context["GITHUB_REPOSITORY"] == "tharunekam/math-work" and context["GITHUB_RUN_ID"] == str(RUN)
     and context["GITHUB_RUN_ATTEMPT"] == "1" and context["GITHUB_SHA"] == HEAD
     and context["GITHUB_WORKFLOW_SHA"] == HEAD
     and context["GITHUB_WORKFLOW_REF"] == "tharunekam/math-work/" + WORKFLOW + "@refs/heads/" + run["head_branch"],
     "Actual host context matches independent run metadata")
need(host["complete"] is False and host["artifact_authentication_succeeded"] is False
     and host["status"] == "REFUSED_OR_INCOMPLETE"
     and host["failure"] == "ValueError: Independent reader did not accept the actual artifact",
     "Wrapper retains real refusal and asserts no acceptance")
need(all(host[k] is False for k in ["new_lean_execution", "runtime_bootstrap_executed", "proof_job_launched",
                                    "publication_performed", "upstream_official_checked"]), "No native rerun or publication claimed")
need(host["download"] == {"bytes": FULL["bytes"], "sha256": FULL["sha256"],
                          "github_token_forwarded_to_artifact_host": False}, "Observed hosted whole-archive hash matches original artifact")

cwd = "/home/runner/work/_temp/e107-root-artifact-auth-1754"
reader_path = "/home/runner/work/math-work/math-work/controls/" + BASE + "audit_artifact.py"
argv = ["/usr/bin/python3", reader_path, cwd + "/inputs/original-proof.zip", "--metadata", cwd + "/evidence/actual-proof-api",
        "--sources", cwd + "/inputs/sources", "--report", cwd + "/evidence/independent-audit.json",
        "--text-output", cwd + "/evidence/authenticated-text"]
need(command == host["reader_execution"] and command["argv"] == argv and command["cwd"] == cwd
     and command["completed"] is True and command["exit_code"] == 1
     and math.isfinite(command["seconds"]) and command["seconds"] >= 0,
     "Exact actual reader command, completed execution and exit code one")
need(audit["argv"] == argv[1:], "Reader itself records the same argv")
for name in ["stdout", "stderr"]:
    need(identity(packet["reader." + name]) == command[name], "Exact reader raw " + name + " identity")
need(packet["reader.stderr"] == packet["hosted-driver.stderr"] == b"", "Both raw stderr streams are empty")
reader_stdout = parse(packet["reader.stdout"])
driver_stdout = parse(packet["hosted-driver.stdout"])
need(reader_stdout == {key: audit[key] for key in ["checks", "complete", "failed_checks", "failure", "status"]},
     "Reader raw stdout and saved audit report agree exactly")
need(driver_stdout == {key: host[key] for key in ["complete", "failure", "status"]},
     "Wrapper raw stdout and saved host report agree exactly")
need(audit["complete"] is False and audit["registered_H2_native_proved"] is False
     and audit["status"] == "REJECTED_OR_INCOMPLETE" and audit["failure"] == "ValueError: Unique actual root result member"
     and audit["checks"] == 3624 and audit["failed_checks"] == 1 and audit["groups"] == [],
     "Observed reader refusal is the ambiguous active-root selector")
need(audit["run_id"] == PROOF_RUN and audit["job_id"] == PROOF_JOB and audit["head_sha"] == PROOF_HEAD
     and audit["artifact_id"] == FULL["id"] and audit["artifact"]["bytes"] == FULL["bytes"]
     and audit["artifact"]["sha256"] == FULL["sha256"], "Failed reader names the correct original proof and archive")
compressed_checks = packet["authenticated-text/checks.json.gz"]
need(identity(compressed_checks) == audit["checks_log"], "Actual compressed check-log identity")
checks = parse(gzip.decompress(compressed_checks))
need(len(checks) == 3624 and sum(row["passed"] is False for row in checks) == 1
     and checks[-1] == {"check": "Unique actual root result member", "passed": False},
     "Gzip CRC-valid check log has exactly the reported final failure")

native_run = parse(packet["actual-proof-api/run.json"])
native_jobs = parse(packet["actual-proof-api/jobs.json"])
native_artifacts = parse(packet["actual-proof-api/artifacts.json"])
native_artifact = parse(packet["actual-proof-api/artifact.json"])
need(native_run["id"] == PROOF_RUN and native_run["head_sha"] == PROOF_HEAD and native_run["run_attempt"] == 1
     and native_run["status"] == "completed" and native_run["conclusion"] == "success", "Original native run remains successful")
need(native_jobs["total_count"] == len(native_jobs["jobs"]) == 1
     and native_jobs["jobs"][0]["id"] == PROOF_JOB and native_jobs["jobs"][0]["run_id"] == PROOF_RUN
     and native_jobs["jobs"][0]["head_sha"] == PROOF_HEAD and native_jobs["jobs"][0]["conclusion"] == "success",
     "Original native job remains successful")
native_matches = [a for a in native_artifacts["artifacts"] if a["id"] == FULL["id"]]
need(len(native_matches) == 1 and native_matches[0] == native_artifact and native_artifact["size_in_bytes"] == FULL["bytes"]
     and native_artifact["digest"] == "sha256:" + FULL["sha256"]
     and native_artifact["workflow_run"]["id"] == PROOF_RUN
     and native_artifact["workflow_run"]["head_sha"] == PROOF_HEAD, "Embedded original artifact API binding")
for name in ["run.json", "jobs.json", "artifact.json"]:
    raw = packet["actual-proof-api/" + name]
    need(raw == packet["authenticated-text/metadata/" + name] and identity(raw) == audit["metadata"][name],
         "Original metadata raw bytes match reader binding: " + name)

need(len(request["sources"]) == len(host["source_fetches"]) == 24, "Exact 24 immutable source fetch records")
expected_names = set(["actual-proof-api/" + n for n in ["artifact.json", "artifacts.json", "jobs.json", "run.json"]]
                     + ["executed-controls/" + n for n in ["request.json", "hosted-run.py", "audit_artifact.py", "workflow.yml"]]
                     + ["context/executed-workflow.yml", "hosted-authentication.json", "reader-command.json", "independent-audit.json",
                        "reader.stdout", "reader.stderr", "hosted-driver.stdout", "hosted-driver.stderr", "authenticated-text/checks.json.gz"]
                     + ["authenticated-text/metadata/" + n for n in ["run.json", "jobs.json", "artifact.json"]])
for index, (source, fetch) in enumerate(zip(request["sources"], host["source_fetches"])):
    api_name = "source-api/" + f"{index:02d}.json"
    obj = parse(packet[api_name])
    source_bytes = base64.b64decode("".join(obj["content"].split()), validate=True)
    need(obj["type"] == "file" and obj["encoding"] == "base64" and obj["sha"] == source["git_blob"]
         and obj["path"] == source["repository_path"] and identity(source_bytes)
         == {k: source[k] for k in ["bytes", "sha256", "git_blob"]}, "Source API decodes to exact requested bytes: " + str(index))
    need(fetch == dict(source, api_response=identity(packet[api_name])), "Exact source API raw response identity: " + str(index))
    destination = source["destination"]
    target = ("authenticated-text/external-closure-sources/" + destination.removeprefix("closure-sources/")
              if destination.startswith("closure-sources/") else "authenticated-text/external-sources/" + destination)
    need(packet[target] == source_bytes, "Retained independently pinned source bytes: " + str(index))
    expected_names.update([api_name, target])
need(set(packet) == expected_names, "Every one of the 68 output files is accounted for")

job_log = (HERE / "job.log").read_text()
need("Process completed with exit code 1" in job_log
     and "SHA256 digest of uploaded artifact zip is " + ZIP_SHA in job_log
     and "Artifact ID " + str(ARTIFACT) in job_log
     and "hosted-run.py: OK" in job_log and "audit_artifact.py: OK" in job_log,
     "Independent actual job log corroborates pins, failure and artifact upload")

report = {"schema": "e107-026b-peer-hosted-failure-binding-review-v1", "complete": True,
          "status": "AUTHENTICATED_ACTUAL_FAILED_AUTHENTICATION_RECEIPT", "checks": len(ROWS),
          "authentication_run": {"id": RUN, "job_id": JOB, "workflow_id": WORKFLOW_ID, "head_sha": HEAD,
                                  "conclusion": "failure"},
          "small_artifact": {"id": ARTIFACT, **identity(archive_bytes), "members": 68, "all_crc_verified": True},
          "controls": host["controls"], "reader_exit_code": command["exit_code"], "reader_failure": audit["failure"],
          "observed_reader_checks": 3624, "observed_reader_failed_checks": 1,
          "full_archive_download_hash_observed_in_source_bound_host": host["download"],
          "full_original_archive_locally_downloaded_or_read": False,
          "full_native_payload_authentication_succeeded": False, "proof_acceptance_inferred": False,
          "original_native_run_status": "success", "duplicate_lean_or_workflow_execution": False,
          "bound_actual_metadata": {n: identity((HERE / n).read_bytes()) for n in ["run.json", "jobs.json", "artifacts.json", "job.log"]},
          "payloads": {n: identity(packet[n]) for n in ["hosted-authentication.json", "independent-audit.json",
               "reader-command.json", "reader.stdout", "reader.stderr", "hosted-driver.stdout", "hosted-driver.stderr"]},
          "checks_passed": ROWS,
          "recommendation": "Preserve this real refusal; correct only the active-root anchor selection through the owning session or use a separately approved fallback. Do not reinterpret the failed reader as full native-payload acceptance."}
(HERE / "failed-receipt-binding-review.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps({"complete": True, "checks": len(ROWS), "status": report["status"], "proof_acceptance_inferred": False}))
