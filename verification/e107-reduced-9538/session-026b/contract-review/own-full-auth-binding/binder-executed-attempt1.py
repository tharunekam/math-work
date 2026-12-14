#!/usr/bin/env python3
"""Bind the actual own hosted full-auth receipt and prepare only Q1/Q2 completion.

Read-only except for two new local output files. No Lean, network, archive code,
large artifact download, Git ref mutation, claim release, or upstream action.
"""
import argparse
import base64
from copy import deepcopy
import hashlib
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
RUN, JOB, WORKFLOW_ID, ARTIFACT = 49256161156, 151538242817, 453298754, 16735279965
HEAD = "4b7ff01141cdeeee2d3c64d1e87ed7ae93f69a1b"
PACKET = "99e71595184011f8b7744cdbb3d30a3ada3810e9"
BASE = "verification/e107-reduced-9538/session-026b/artifact-auth-v2/"
WORKFLOW = ".github/workflows/e107-root-artifact-auth-026b.yml"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
ZIP_BYTES = 64048
ZIP_SHA = "cd866f260120198b546f6f235a257251f8a9bb096c339885732c4025f35bb481"
REQUEST_SHA = "2cac255674a7b5e62d04974fc630c59d0a4f11e3766411f829b661886546fee4"
WORKFLOW_SHA = "361df1abb09daebc9a1d943dad2e21527c7c16c441c756031446f90932241c94"
REPORT_SHA = "9d543970a3bde5c01064fd474a0e222db3f264d4948e247c83a7bb9bdbe20b82"
TEMPLATE_SHA = "a7c82577adf05a6c7dd704955b6fbee11734ed460c819a67a20a36d2a7fe69cb"
COMPACT_SHA = "27acef12b613e0cd7984246571708eac456546dbe4bbdaf6ebaaeaabfbaa061f"
PINS = {
    "authenticate_root_gate_v2.py": "807d477d2f6554d0bdc3da3a963873e570b26dc29ff64533a9a03f53fd97adfc",
    "lean-module.cpp": "a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d",
    "run_auth.py": "85b3b275d79bc09232fb6edd8791826148cec98f54efb8323b1a07cc7f7c8b83",
    "workflow.inert.yml": "f5dbe56e2399e87a64c3a62b78eed0eb4a215fe1b76cc5bf7cbfcc6c9b7af09c",
    "request.json": REQUEST_SHA,
}
STATUS = "AUTHENTICATED_FULL_NATIVE_Q1_Q2_AND_REGISTERED_H2"
CHECKS = []


def need(value, label):
    CHECKS.append({"check": label, "passed": bool(value)})
    if not value:
        raise ValueError(label)


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def short_fp(data):
    return {k: v for k, v in fp(data).items() if k != "git_blob"}


def parse(data):
    def pairs(items):
        value = {}
        for key, item in items:
            if key in value:
                raise ValueError("Duplicate JSON key: " + key)
            value[key] = item
        return value
    def bad(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=bad)


def git_read(repo, commit, path):
    need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Exact immutable Git commit identifier")
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), "show", commit + ":" + path],
                            capture_output=True, timeout=60, check=False)
    need(result.returncode == 0 and result.stderr == b"", "Exact immutable Git bytes: " + path)
    return result.stdout


def bind(args, report):
    template_raw = (HERE / "Q1_Q2_COMPLETION_PENDING.json").read_bytes()
    compact_raw = (HERE / "v2-compact-authentication.json").read_bytes()
    need(fp(template_raw)["sha256"] == TEMPLATE_SHA and fp(compact_raw)["sha256"] == COMPACT_SHA,
         "Original immutable template and actual compact authentication")
    template, compact = parse(template_raw), parse(compact_raw)
    need(template["template_only"] is True and template["claims_released"] is False, "Original template remains pending and unchanged")
    raw_metadata = {n: (args.run_directory / n).read_bytes() for n in ("run.json", "jobs.json", "artifacts.json")}
    run, jobs, artifacts = [parse(raw_metadata[n]) for n in ("run.json", "jobs.json", "artifacts.json")]
    need(run["id"] == RUN and run["head_sha"] == HEAD and run["run_attempt"] == 1
         and run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW and run["head_branch"] == BRANCH
         and run["repository"]["full_name"] == "tharunekam/math-work" and run["event"] == "push"
         and run["status"] == "completed" and run["conclusion"] == "success", "Exact genuine successful authentication run")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Complete sole authentication job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == JOB and job["run_id"] == RUN and job["head_sha"] == HEAD and job["run_attempt"] == 1
         and job["name"] == "authenticate-original-full-artifact" and job["status"] == "completed"
         and job["conclusion"] == "success", "Actual successful original full-auth job")
    steps = {s["name"]: s for s in job["steps"]}
    for name in ("Read the immutable reviewed authentication packet", "Read exact native-run controls without executing them",
                 "Read the six exact original source blobs without executing them", "Check every executable and request before starting authentication",
                 "Authenticate both exact artifacts with the reviewed full reader", "Retain complete authentication report and raw command streams even on failure"):
        need(steps[name]["status"] == "completed" and steps[name]["conclusion"] == "success", "Actual successful full-auth step: " + name)
    need(artifacts["total_count"] == len(artifacts["artifacts"]) == 1, "Complete sole small receipt artifact inventory")
    artifact = artifacts["artifacts"][0]
    need(artifact["id"] == ARTIFACT and artifact["name"] == f"e107-full-artifact-auth-026b-49248379289-{RUN}-1"
         and artifact["size_in_bytes"] == ZIP_BYTES and artifact["digest"] == "sha256:" + ZIP_SHA
         and artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD
         and artifact["expired"] is False, "Actual source-bound small receipt API identity")
    archive_path = args.run_directory / "receipt.zip"
    raw_zip = archive_path.read_bytes()
    need(len(raw_zip) == ZIP_BYTES and fp(raw_zip)["sha256"] == ZIP_SHA, "Full small receipt byte identity")
    packet, inventory = {}, []
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        need(len(names) == len(set(names)) == 44, "Exact unique 44-member small receipt")
        for info in infos:
            n, p = info.filename, PurePosixPath(info.filename)
            need(n and not p.is_absolute() and ".." not in p.parts and "\\" not in n and "\0" not in n
                 and str(p) == n and info.orig_filename == n and not info.is_dir()
                 and not stat.S_ISLNK(info.external_attr >> 16) and not (info.flag_bits & 1)
                 and info.compress_type in (0, 8) and info.file_size <= 1024 * 1024, "Safe bounded actual receipt member: " + n)
            raw = archive.read(info)
            need(len(raw) == info.file_size, "Every actual small receipt payload CRC: " + n)
            packet[n] = raw
            inventory.append({"path": n, "crc32": f"{info.CRC:08x}", **fp(raw)})
    manifest = parse(packet["result/small-artifact-manifest.json"])
    indexed = {r["path"]: r for r in manifest["files"]}
    result_files = {n.removeprefix("result/") for n in packet if n.startswith("result/")} - {"small-artifact-manifest.json"}
    need(len(indexed) == len(manifest["files"]) and set(indexed) == result_files
         and manifest["artifact_payload_code_executed"] is False and manifest["downloaded_zips_included"] is False,
         "Complete original small artifact manifest")
    for name, row in indexed.items():
        need(short_fp(packet["result/" + name]) == {k: row[k] for k in ("bytes", "sha256")}, "Every small manifest payload: " + name)
    need(manifest["total_bytes"] == sum(len(packet["result/" + n]) for n in result_files), "Exact manifest byte total")
    report.update(artifact={"id": ARTIFACT, "members": 44, **fp(raw_zip)}, inventory=inventory,
        actual_metadata={k: fp(v) for k, v in raw_metadata.items()})
    source = {}
    for name, digest in PINS.items():
        raw = packet["result/reviewed-source/" + name]
        need(fp(raw)["sha256"] == digest and raw == git_read(args.repository, PACKET, BASE + name),
             "Exact frozen reviewed source from packet commit: " + name)
        source[name] = raw
    request = parse(source["request.json"])
    need(request["enabled"] is True and request["session_id"] == "sess-20261214-0607-026b"
         and request["permissions"] == {"actions": "read", "contents": "read"}, "Actual enabled reviewed read-only request")
    for name in PINS.keys() - {"request.json"}:
        need(request["code"][name] == fp(source[name]), "Request code pin matches executed source: " + name)
    need(request["execution"] == {"artifact_code_execution": False, "fresh_lean_execution": False,
         "full_zip_required": True, "git_ref_mutation": False, "job_log_downloaded": False, "reader_require_pass": True},
         "Exact full-only no-native-execution policy")
    workflow = packet["result/executed-workflow.yml"]
    expected_workflow = source["workflow.inert.yml"].replace(b"__AUTH_PACKET_COMMIT__", PACKET.encode()).replace(b"__AUTH_REQUEST_SHA256__", REQUEST_SHA.encode())
    need(source["workflow.inert.yml"].count(b"__AUTH_PACKET_COMMIT__") == 2
         and source["workflow.inert.yml"].count(b"__AUTH_REQUEST_SHA256__") == 1
         and workflow == expected_workflow == git_read(args.repository, HEAD, WORKFLOW)
         and fp(workflow)["sha256"] == WORKFLOW_SHA, "Only the exact two reviewed activation substitutions")
    workflow_api = parse(packet["result/api-executing-workflow.stdout"])
    decoded_workflow = base64.b64decode("".join(workflow_api["content"].split()), validate=True)
    need(workflow_api["type"] == "file" and workflow_api["encoding"] == "base64" and workflow_api["path"] == WORKFLOW
         and workflow_api["sha"] == fp(workflow)["git_blob"] and decoded_workflow == workflow, "Actual executing workflow API bytes")
    context = {"GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_REPOSITORY": "tharunekam/math-work",
               "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": str(RUN), "GITHUB_SHA": HEAD, "GITHUB_WORKFLOW_SHA": HEAD,
               "GITHUB_WORKFLOW_REF": "tharunekam/math-work/" + WORKFLOW + "@refs/heads/" + BRANCH}
    need(parse(packet["context/workflow-context.json"]) == parse(packet["result/auth-run-context.json"]) == context,
         "Actual source-bound execution context")
    execution, auth = parse(packet["result/execution.json"]), parse(packet["result/authentication.json"])
    need(execution["schema"] == "e107-hosted-full-auth-execution-v2" and execution["complete"] is True
         and execution["failure"] is None and execution["status"] == STATUS and execution["packet_commit"] == PACKET
         and execution["request_sha256"] == REQUEST_SHA and execution["code"] == request["code"]
         and execution["target"] == request["target"], "Actual complete wrapper execution and immutable packet binding")
    for key in ("fresh_lean_execution", "git_ref_mutation", "artifact_code_execution", "job_log_downloaded"):
        need(execution[key] is False, "Wrapper honest scope: " + key)
    need(execution["reader_report"] == fp(packet["result/authentication.json"])
         and fp(packet["result/authentication.json"])["sha256"] == REPORT_SHA, "Actual complete native reader report bytes")
    root = "/home/runner/work/math-work/math-work"
    cwd = root + "/auth-packet/" + BASE.removesuffix("/")
    result_dir = "/home/runner/work/_temp/e107-artifact-auth-v2/result"
    specs = []
    for label, folder, commit in (("packet-head", "auth-packet", PACKET), ("native-head", "native-controls", request["target"]["head_sha"]),
                                  ("source-head", "original-sources", request["target"]["source_head"])):
        specs.append((label, ["git", "-C", root + "/" + folder, "rev-parse", "HEAD"], 120, (commit + "\n").encode()))
    api_prefix = ["gh", "api", "--hostname", "github.com", "--method", "GET", "-H", "Accept: application/vnd.github+json", "-H", "X-GitHub-Api-Version: 2022-11-28"]
    routes = [("api-run", "actions/runs/49248379289"), ("api-attempt", "actions/runs/49248379289/attempts/1"),
              ("api-jobs", "actions/runs/49248379289/attempts/1/jobs?per_page=100"),
              ("api-artifacts", "actions/runs/49248379289/artifacts?per_page=100"),
              ("api-executing-workflow", "contents/" + WORKFLOW + "?ref=" + HEAD)]
    specs += [(label, api_prefix + ["repos/tharunekam/math-work/" + route], 120, None) for label, route in routes]
    reader_argv = ["/usr/bin/python3", "-I", cwd + "/authenticate_root_gate_v2.py", "--text-zip",
        "/home/runner/work/_temp/e107-artifact-downloads-v2/text.zip", "--full-zip", "/home/runner/work/_temp/e107-artifact-downloads-v2/full.zip",
        "--run-json", result_dir + "/api-run.stdout", "--jobs-json", result_dir + "/api-jobs.stdout", "--artifacts-json", result_dir + "/api-artifacts.stdout",
        "--repo", root + "/native-controls", "--serializer-source", cwd + "/lean-module.cpp", "--output", result_dir + "/authentication.json", "--require-pass"]
    specs.append(("authenticate-full", reader_argv, 1800, None))
    need(len(execution["commands"]) == len(specs) == 9, "Exactly the nine original wrapper commands")
    accounted = {"context/driver.stdout", "context/driver.stderr", "context/pin-check.stdout", "context/pin-check.stderr", "context/workflow-context.json"}
    for record, (label, argv, timeout, wanted_stdout) in zip(execution["commands"], specs):
        need(record["label"] == label and record["argv"] == argv and record["cwd"] == cwd
             and record["timeout_seconds"] == timeout and record["timed_out"] is False and record["completed"] is True
             and type(record["exit_code"]) is int and record["exit_code"] == 0 and math.isfinite(record["seconds"])
             and 0 <= record["seconds"] <= timeout + 1, "Actual exact completed wrapper command: " + label)
        need(parse(packet["result/" + label + ".command.json"]) == record, "Actual original command receipt equality: " + label)
        accounted.add("result/" + label + ".command.json")
        for kind in ("stdout", "stderr"):
            name = label + "." + kind
            need(record[kind] == name and short_fp(packet["result/" + name]) == record[kind + "_identity"], "Exact raw wrapper command stream: " + name)
            accounted.add("result/" + name)
        need(packet["result/" + label + ".stderr"] == b"", "Empty actual wrapper command stderr: " + label)
        if wanted_stdout is not None:
            need(packet["result/" + label + ".stdout"] == wanted_stdout, "Actual immutable checkout revision: " + label)
    native_run = parse(packet["result/api-run.stdout"])
    native_attempt = parse(packet["result/api-attempt.stdout"])
    native_jobs = parse(packet["result/api-jobs.stdout"])
    native_artifacts = parse(packet["result/api-artifacts.stdout"])
    target = request["target"]
    for obj in (native_run, native_attempt):
        need(obj["id"] == target["run_id"] and obj["run_attempt"] == target["run_attempt"]
             and obj["head_sha"] == target["head_sha"] and obj["workflow_id"] == target["workflow_id"]
             and obj["path"] == target["workflow_path"] and obj["repository"]["full_name"] == target["repository"]
             and obj["status"] == "completed" and obj["conclusion"] == "success", "Actual original successful native run/attempt binding")
    need(native_jobs["total_count"] == len(native_jobs["jobs"]) == 1, "Complete original native job metadata")
    native_job = native_jobs["jobs"][0]
    need(native_job["id"] == target["job_id"] and native_job["run_id"] == target["run_id"]
         and native_job["head_sha"] == target["head_sha"] and native_job["conclusion"] == "success", "Exact original successful native job")
    need(native_artifacts["total_count"] == len(native_artifacts["artifacts"]) == 2, "Complete original full and compact artifact metadata")
    for kind, expected in request["artifacts"].items():
        matches = [a for a in native_artifacts["artifacts"] if a["id"] == expected["id"]]
        need(len(matches) == 1 and matches[0] == execution["selected_artifacts"][kind], "Actual selected original artifact: " + kind)
        item = matches[0]
        need(item["size_in_bytes"] == expected["bytes"] and item["digest"] == "sha256:" + expected["sha256"]
             and item["name"] == expected["name"] and item["workflow_run"]["id"] == target["run_id"]
             and item["workflow_run"]["head_sha"] == target["head_sha"], "Actual original artifact digest and source binding: " + kind)
        download = parse(packet["result/download-" + kind + ".json"])
        need(download["complete"] is True and download["failure"] is None and download["expected"] == expected
             and download["observed"] == {k: expected[k] for k in ("bytes", "sha256")}
             and download["credentials_forwarded_to_download"] is False and download["api_host"] == "api.github.com"
             and download["api_path"] == "/repos/tharunekam/math-work/actions/artifacts/" + str(expected["id"]) + "/zip"
             and download["api_status"] == 302, "Actual complete source-bound original archive download: " + kind)
    need(auth["schema"] == "e107-026b-independent-root-gate-authentication-v1" and auth["complete"] is True
         and auth["failure"] is None and auth["status"] == STATUS and auth["checks"] == 102315
         and auth["full_binary_payloads_authenticated"] is True and auth["original_zip_bytes_authenticated"] is True,
         "Actual full reader satisfies original completion template")
    for key in ("fresh_lean_execution", "publication_performed", "remote_mutation", "upstream_official_acceptance", "job_log_export_independently_authenticated"):
        need(auth[key] is False, "Original full reader honest boundary: " + key)
    for key in ("authenticator", "controls", "compact_artifact", "github", "retained_terminal_result", "runtime",
                "source_graph", "original_reports", "native_transcript"):
        need(auth[key] == compact[key], "Full result extends the same previously authenticated compact evidence: " + key)
    need(auth["authenticator"]["sha256"] == template["required_full_authentication"]["reader_sha256"]
         and auth["status"] == template["required_full_authentication"]["required_reader_status"], "Exact reader/status specified by original untouched template")
    full = auth["full_artifact"]
    need(full["id"] == 16732672604 and full["bytes"] == 559709559
         and full["sha256"] == "6883ad2d0b7a3cc61f8dfd761fd98829ddcce4e833e601578514c2fb78b43b0d"
         and full["members"] == full["files"] == 508 and full["native_object_payloads"] == 75 and full["original_zips"] == 11
         and full["all_outer_payload_hashes_and_crc_verified"] is True and full["nested_zip_crc_verified"] is True
         and full["serializer_source"] == fp(source["lean-module.cpp"]), "Complete original archive, 11 original cohorts and 75 actual native objects")
    for name, identity in auth["actual_metadata"].items():
        need(fp(packet["result/" + name]) == identity, "Actual full reader metadata binding: " + name)
    native = auth["native_transcript"]
    need(native["commands"] == 12 and native["strict_compilations"] == native["fresh_kernel_replays"] == 6
         and native["literal_contracts"] == 6 and native["source_payloads"] == 75 and native["reused_modules"] == 69
         and native["q1_exact"] == template["scopes"][0]["exact_type"]
         and native["q2_exact"] == template["scopes"][1]["exact_type"], "Exact original 12-command six-module native proof and literal Q1/Q2 contracts")
    for scope in template["scopes"]:
        raw = git_read(args.repository, scope["immutable_checked_source_commit"], scope["source"]["path"])
        identity = fp(raw)
        need(all(identity[k] == scope["source"][k] for k in identity), "Original owned theorem source and credit preserved: " + scope["claim"])
        named = [a for a in native["named_axiom_reports"] if a["name"] == scope["theorem"]]
        need(named == [scope["named_axiom_report"]] and scope["additional_premises"] == 0, "Same original exact theorem axiom/type contract: " + scope["claim"])
    for item in native["named_axiom_reports"]:
        need(set(item["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, "No nonstandard axiom in original named report")
    need(parse(packet["result/authenticate-full.stdout"]) == {k: auth[k] for k in ("checks", "complete", "failure", "full_binary_payloads_authenticated", "status")}
         and parse(packet["context/driver.stdout"]) == {k: execution[k] for k in ("complete", "failure", "status")}, "Actual raw reader/wrapper output equals complete reports")
    expected_pin_stdout = "".join("auth-packet/" + BASE + name + ": OK\n" for name in
                                  ("run_auth.py", "authenticate_root_gate_v2.py", "lean-module.cpp", "request.json"))
    need(packet["context/pin-check.stdout"].decode() == expected_pin_stdout
         and packet["context/pin-check.stderr"] == packet["context/driver.stderr"] == b"", "Actual executing-code pin checks and clean outer streams")
    accounted |= {"result/reviewed-source/" + n for n in PINS}
    accounted |= {"result/" + n for n in ("auth-run-context.json", "authentication.json", "download-full.json", "download-text.json",
                                         "executed-workflow.yml", "execution.json", "small-artifact-manifest.json")}
    need(set(packet) == accounted, "Every one of the 44 actual receipt members is independently accounted for")
    need(fp((HERE / "Q1_Q2_COMPLETION_PENDING.json").read_bytes())["sha256"] == TEMPLATE_SHA, "Original completion template was not modified")
    report.update(complete=True, status="AUTHENTICATED_OWN_FULL_NATIVE_RECEIPT_FOR_Q1_Q2", completion_eligible=True,
        authentication_run={"run_id": RUN, "job_id": JOB, "head_sha": HEAD, "workflow_id": WORKFLOW_ID, "packet_commit": PACKET},
        original_native_run=target, reader_execution=execution["commands"][-1], reader_report=fp(packet["result/authentication.json"]),
        wrapper_report=fp(packet["result/execution.json"]), original_full_artifact=full, reviewed_code=request["code"],
        literal_contracts=6, fresh_native_pairs=6, original_native_commands=12, owned_scopes=[s["claim"] for s in template["scopes"]],
        local_full_original_archive_read=False, hosted_full_original_archive_authenticated=True,
        scope_boundary="Only the two existing session026b Q1/Q2 integration claims are eligible for parent ledger completion. Original sources and authorship remain unchanged; no upstream stock Q1/Q2, PR, merge, or fresh full runtime replay is inferred.")
    completion = deepcopy(template)
    completion.update(schema="e107-owned-q1-q2-actual-completion-record-v1", template_only=False,
        status="NATIVE_PROVED_READY_FOR_PARENT_LEDGER_RELEASE", claims_released=False,
        original_pending_template={"path": "Q1_Q2_COMPLETION_PENDING.json", **fp(template_raw)},
        peer_evidence_adapter_used=False, new_lean_execution=False, remote_mutation=False,
        actual_full_authentication={"run_id": RUN, "attempt": 1, "job_id": JOB, "workflow_id": WORKFLOW_ID, "head_sha": HEAD,
            "packet_commit": PACKET, "artifact_id": ARTIFACT, "artifact": fp(raw_zip),
            "reader_report": fp(packet["result/authentication.json"]), "wrapper_report": fp(packet["result/execution.json"]),
            "reader_command": execution["commands"][-1], "original_full_artifact": full, "reported_reader_checks": auth["checks"]},
        parent_ledger_update_required=True)
    full_requirement = completion["required_full_authentication"]
    full_requirement.update(status="SATISFIED_BY_ACTUAL_SOURCE_BOUND_HOSTED_EXECUTION",
        execution_report_sha256=fp(packet["result/execution.json"])["sha256"], hosted_auth_artifact_id=ARTIFACT,
        hosted_auth_artifact_sha256=ZIP_SHA, hosted_auth_head_sha=HEAD, hosted_auth_job_id=JOB, hosted_auth_run_id=RUN,
        reader_report_bytes=len(packet["result/authentication.json"]), reader_report_git_blob=fp(packet["result/authentication.json"])["git_blob"],
        reader_report_sha256=REPORT_SHA)
    for scope in completion["scopes"]:
        scope["current_status"] = "NATIVE_PROVED_PENDING_PARENT_LEDGER_RELEASE"
        scope["actual_full_authentication_run_id"] = RUN
    report["completion_record"] = completion
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("run-directory", "repository", "output", "completion"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    if args.output.exists() or args.completion.exists():
        parser.error("Refusing to overwrite prior binding or completion evidence")
    report = {"schema": "e107-026b-own-full-auth-small-receipt-binding-v1", "complete": False,
        "completion_eligible": False, "status": "REJECTED_OR_INCOMPLETE", "failure": None,
        "claims_released": False, "new_lean_execution": False, "remote_mutation": False,
        "large_original_archive_download": False, "reproducer": fp(Path(__file__).read_bytes()), "argv": sys.argv}
    try:
        code = bind(args, report)
    except Exception as error:
        code = 1
        report["failure"] = type(error).__name__ + ": " + str(error)
    completion = report.pop("completion_record", None)
    if code == 0:
        need(completion is not None, "Completion is only generated after all actual bindings pass")
    report.update(exit_code=code, checks=len(CHECKS), failed_checks=sum(not c["passed"] for c in CHECKS), checks_log=CHECKS)
    if code == 0:
        completion["independent_receipt_binding"] = {"report_path": str(args.output), "reproducer": report["reproducer"], "checks": report["checks"]}
        completion_bytes = (json.dumps(completion, indent=2, sort_keys=True) + "\n").encode()
        with args.completion.open("xb") as stream:
            stream.write(completion_bytes)
        report["completion_record"] = {"path": str(args.completion), **fp(completion_bytes)}
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("complete", "completion_eligible", "status", "checks", "failure", "exit_code")}, sort_keys=True))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
