#!/usr/bin/env python3
"""Independently bind the E128 receipt-only hosted audit to actual Actions output.

Reads data only; never imports or executes uploaded files. This is not a new
Lean/kernel replay and does not rehash the omitted original object bodies.
The caller supplies the reviewed source-manifest/workflow digests and activation.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import time
import traceback
import zipfile

sys.dont_write_bytecode = True
SESSION = "sess-20261214-0607-026b"
SCOPE = "d2_full_receipt_closeout_026b"
REPOSITORY = "tharunekam/math-work"
BRANCH = "swarm/problem-Erdos128.erdos_128"
CLAIM = "2de3d8d7b2eaa1249388c9ccea257d42fa765ad0"
PREFIX = "verification/erdos128/session-026b/d2-closeout"
WORKFLOW = ".github/workflows/erdos128-d2-receipt-closeout-session-026b.yml"
ORIGINAL_ACTIVATION = "557df7a130380f9fa441082580f8239fcf2c6bf9"
ORIGINAL_ARCHIVES = "4cc6987098a87798c8092a539febecbe2004302e"
ORIGINAL_SOURCE = "f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c"
ORIGINAL_TREE = "f92fd0bb21e6f80529a1d83eb52ae81f64b833d5"
ORIGINAL_RUN = {"id": 49250059132, "attempt": 1, "activation": ORIGINAL_ACTIVATION, "workflow_id": 453243960}
PLAN = {"bytes": 155601, "sha256": "ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4", "git_blob": "4d1334cabcf5a0a03205007ad3201ff4691a59c1"}
INDEX = {"bytes": 46816, "sha256": "1ca9e0633cb5b99ec876f1e52873a04663c4b9189ba69ae1891e2a103557e121", "git_blob": "68cbd5c2f7e76ab2b788febec060a116061acd61"}
SHARD_READER = {"bytes": 9539, "sha256": "fcb55466f692ab453399a4f57ca08eddbd7c86385f9818d12d8d77f6e61bb571", "git_blob": "0c0701aee264452fd47730e7698c1b79136daef2"}
FINAL_READER = {"bytes": 43225, "sha256": "34f2dcfb87ea464064edc963bc2344fd544d7bade9329352da359dbfb847b30b", "git_blob": "954a6748339e6ce79ebbfb945feeb0e222db08ff"}
CONTRACT = {"bytes": 2539, "sha256": "9a3c149348948035b8b45e4872e83688bc7260e3f54c2e1ca882df76f6c07653", "git_blob": "b0828a828041c0c08440c763d2a9080a3002a65f"}
COUNTS = {"shards": 24, "leaves": 1272, "strict_compile_kernel_pairs": 1676, "named_axiom_reports": 11010,
          "final_raw_proof_commands": 1472, "final_fresh_pairs": 44, "final_named_reports": 1314,
          "final_literal_contracts": 5, "final_imported_modules": 1286, "final_source_modules": 1329,
          "final_data_inputs": 7, "final_object_metadata_entries": 1330}
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
ROLES = [f"s{i:02d}" for i in range(24)] + ["final"]
SUMMARY_STATUS = "COMPLETE_ORIGINAL_D2_RECEIPT_AUDIT_NO_NEW_OBJECT_BODY_REHASH"
FINAL_STATUS = "AUTHENTICATED_ORIGINAL_D2_DONOR_ROWS_RECEIPTS_NO_NEW_OBJECT_BODY_REHASH"
SUCCESS_STATUS = "AUTHENTICATED_HOSTED_ORIGINAL_D2_RECEIPT_AUDIT_NO_NEW_OBJECT_BODY_REHASH"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")


def utc():
    return datetime.now(timezone.utc).isoformat()


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def bound(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def safe_path(name):
    if not isinstance(name, str) or not name or "\\" in name or "\x00" in name or name.startswith("/"):
        raise ValueError("Unsafe relative path")
    parts = name.split("/")
    if any(part in ("", ".", "..") or ":" in part for part in parts):
        raise ValueError("Unsafe relative path component")
    if str(PurePosixPath(name)) != name:
        raise ValueError("Noncanonical relative path")
    return name


def time_value(value):
    if not isinstance(value, str):
        raise ValueError("Timestamp must be a string")
    result = datetime.fromisoformat(value.replace("Z", "+00:00"))
    if result.tzinfo is None:
        raise ValueError("Timestamp must identify timezone")
    return result


class Audit:
    def __init__(self):
        self.stage = "initial"
        self.checks = []
        self.partial = {}

    def require(self, value, message):
        ok = bool(value)
        self.checks.append({"passed": ok, "check": message})
        if not ok:
            raise ValueError(message)


def zip_data(path, audit):
    audit.stage = "whole hosted output ZIP identity and safe complete inventory"
    raw_archive = Path(path).read_bytes()
    audit.require(0 < len(raw_archive) <= 256 * 1024 * 1024, "Bounded complete audit output ZIP")
    files, dirs, seen, total = {}, [], set(), 0
    with zipfile.ZipFile(io.BytesIO(raw_archive)) as archive:
        members = archive.infolist()
        audit.require(0 < len(members) <= 10000, "Audit output ZIP member count bound")
        for info in members:
            directory = info.is_dir()
            name = safe_path(info.filename[:-1] if directory else info.filename)
            audit.require(name not in seen and not (info.flag_bits & 1), "Unique unencrypted ZIP entry: " + name)
            seen.add(name)
            mode = stat.S_IFMT(info.external_attr >> 16)
            audit.require(mode in (0, stat.S_IFREG, stat.S_IFDIR), "No ZIP link/special entry: " + name)
            audit.require(mode != stat.S_IFREG if directory else mode != stat.S_IFDIR,
                          "ZIP directory mode agrees with path: " + name)
            audit.require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "ZIP compression kind: " + name)
            audit.require(0 <= info.file_size <= 64 * 1024 * 1024, "ZIP member size bound: " + name)
            total += info.file_size
            audit.require(total <= 512 * 1024 * 1024, "Expanded output ZIP bound")
            content = archive.read(info)  # Includes the CRC check for every member, including directories.
            audit.require(len(content) == info.file_size, "Exact ZIP member size/CRC: " + name)
            if directory:
                audit.require(content == b"" and info.CRC == 0, "Empty valid directory member: " + name)
                dirs.append(name)
            else:
                files[name] = content
        for name in seen:
            for parent in PurePosixPath(name).parents:
                if str(parent) != ".":
                    audit.require(str(parent) not in files, "No file/directory prefix collision: " + name)
    audit.require(files and "AUDIT_OUTPUT_MANIFEST.json" in files and "audit-summary.json" in files,
                  "Complete audit manifest and summary exist")
    return files, binding(raw_archive), {"members": len(members), "files": len(files), "directories": len(dirs),
                                        "expanded_bytes": total, "all_member_crc_checked": True}


def bind_file(files, entry, audit, label):
    path = safe_path(entry["path"])
    audit.require(path in files and binding(files[path]) == bound(entry), "Exact output file binding: " + label)
    return files[path]


def bind_new_actions(meta, args, archive_binding, audit):
    audit.stage = "actual new Actions run, attempt, jobs and complete artifact"
    audit.require(set(meta) == {"run", "jobs", "artifacts", "artifact"}, "Exact actual new-run metadata schema")
    run, jobs, artifacts, artifact = (meta[k] for k in ("run", "jobs", "artifacts", "artifact"))
    audit.require(run["repository"]["full_name"] == REPOSITORY and run["head_sha"] == args.activation_commit and
                  run["head_branch"] == BRANCH and run["event"] == "push" and run["run_attempt"] == 1 and
                  run["status"] == "completed" and run["conclusion"] == "success" and
                  run["path"].split("@")[0] == WORKFLOW, "Actual successful reviewed workflow activation")
    audit.require(jobs["total_count"] == len(jobs["jobs"]) == 1, "One receipt-only audit job")
    for job in jobs["jobs"]:
        audit.require(job["run_id"] == run["id"] and job["run_attempt"] == 1 and job["head_sha"] == args.activation_commit and
                      job["status"] == "completed" and job["conclusion"] == "success", "Actual successful audit job identity")
        steps = job["steps"]
        audit.require(steps and all(step["status"] == "completed" and step["conclusion"] in ("success", "skipped") for step in steps),
                      "No failed or unfinished audit job step")
    audit.require(artifacts["total_count"] == len(artifacts["artifacts"]) == 1 and artifacts["artifacts"][0] == artifact,
                  "One complete actual audit artifact")
    audit.require(artifact["name"] == f"e128-d2-receipt-audit-session-026b-{run['id']}-1" and artifact["expired"] is False and
                  artifact["workflow_run"]["id"] == run["id"] and artifact["workflow_run"]["head_sha"] == args.activation_commit,
                  "Actual audit artifact name/run/activation")
    audit.require(artifact["size_in_bytes"] == archive_binding["bytes"] and
                  artifact["digest"] == "sha256:" + archive_binding["sha256"], "Full original downloaded audit ZIP digest")
    return run, jobs["jobs"][0]


def manifest_and_sources(files, args, audit):
    audit.stage = "complete output manifest and independently reviewed source closure"
    manifest = decode(files["AUDIT_OUTPUT_MANIFEST.json"])
    audit.require(manifest["schema_version"] == 1 and manifest["session_id"] == SESSION and manifest["scope"] == SCOPE and
                  manifest["claim_commit"] == CLAIM and manifest["audit_activation_commit"] == args.activation_commit and
                  manifest["status"] == SUMMARY_STATUS and manifest["complete"] is True, "Complete manifest exact scope")
    paths = [entry["path"] for entry in manifest["files"]]
    audit.require(paths == sorted(set(paths)) and set(paths) == set(files) - {"AUDIT_OUTPUT_MANIFEST.json"},
                  "Manifest covers every uploaded file exactly once")
    for entry in manifest["files"]:
        bind_file(files, entry, audit, entry["path"])
    audit.require("failure.json" not in files, "No failure prefix in a successful result")
    source_raw = Path(args.source_manifest).read_bytes()
    audit.require(binding(source_raw)["sha256"] == args.manifest_sha256 and
                  files["provenance/source-control-manifest.json"] == source_raw, "Actual manifest equals independently frozen bytes")
    source = decode(source_raw)
    audit.require(source["schema_version"] == 1 and source["session_id"] == SESSION and source["scope"] == SCOPE and
                  source["claim_commit"] == CLAIM and source["repository"] == REPOSITORY and source["branch"] == BRANCH,
                  "Source manifest ownership/repository")
    roles = {entry["role"]: entry for entry in source["source_files"]}
    audit.require(set(roles) == {"driver", "final_reader", "shard_reader", "outer_reader", "plan", "archive_index"} and
                  len(source["source_files"]) == 6, "Exact six reviewed source roles")
    for row in source["source_files"]:
        safe_path(row["path"])
        audit.require(type(row["bytes"]) is int and row["bytes"] > 0 and HEX64.fullmatch(row["sha256"]) and
                      HEX40.fullmatch(row["git_blob"]), "Source binding shape: " + row["role"])
    audit.require(bound(roles["outer_reader"]) == binding(Path(__file__).read_bytes()), "Actual outer reader is frozen source")
    audit.require(bound(roles["shard_reader"]) == SHARD_READER and bound(roles["final_reader"]) == FINAL_READER and bound(roles["plan"]) == PLAN and
                  bound(roles["archive_index"]) == INDEX, "Original unchanged reader/plan/index pins")
    audit.require(binding(files["provenance/original-plan.json"]) == PLAN and
                  binding(files["provenance/original-archive-index.json"]) == INDEX, "Actual preserved original plan/index bytes")
    plan = decode(files["provenance/original-plan.json"])
    controls = plan["harness_files"] + plan["adapter_files"] + [plan["source_materialization"][key] for key in ("request", "commit_payload")]
    by_path = {row["path"]: bound(row) for row in source["original_controls"]}
    audit.require(len(source["original_controls"]) == len(by_path) == 23 and
                  by_path == {row["path"]: bound(row) for row in controls}, "Exact original23-file source/parser/materialization closure")
    audit.require(bound(source["original_plan"]) == PLAN and source["original_plan"]["commit"] == ORIGINAL_ACTIVATION and
                  bound(source["original_archive_index"]) == INDEX and source["original_archive_index"]["commit"] == ORIGINAL_ARCHIVES,
                  "Immutable original source/index commits")
    workflow_raw = files["provenance/prepared-workflow.yml"]
    audit.require(binding(workflow_raw)["sha256"] == args.workflow_sha256, "Actual hosted workflow equals reviewed workflow bytes")
    context = decode(files["provenance/activation-context.json"])
    expected = {"audit_activation_commit": args.activation_commit, "source_packet_commit": args.source_commit,
                "workflow_sha256": args.workflow_sha256, "source_control_manifest_sha256": args.manifest_sha256,
                "session_id": SESSION, "scope": SCOPE, "claim_commit": CLAIM}
    audit.require(all(context.get(key) == value for key, value in expected.items()), "Hosted activation binds reviewed source and workflow")
    observed_controls = decode(files["provenance/control-bindings.json"])
    observed_source_rows = {row["role"]: row for row in observed_controls["source_files"]}
    audit.require(len(observed_controls["source_files"]) == len(observed_source_rows) == 6 and set(observed_source_rows) == set(roles),
                  "Actual driver bound all six immutable source files")
    for role, row in roles.items():
        actual = observed_source_rows[role]
        audit.require(actual["path"] == row["path"] and actual["source_commit"] == args.source_commit and bound(actual) == bound(row),
                      "Actual hosted source file matches frozen manifest: " + role)
    audit.require(observed_controls["original_commit"] == ORIGINAL_ACTIVATION and observed_controls["original_controls"] == controls and
                  observed_controls["all_original_controls_verified_before_import"] is True and
                  observed_controls["original_shard_reader"] == SHARD_READER and observed_controls["new_final_reader"] == FINAL_READER,
                  "Original imported code authenticated before execution")
    return manifest, source, roles, plan, by_path, context


def original_metadata_and_archives(files, summary, audit):
    audit.stage = "actual original run and25 immutable durable receipt ZIP bindings"
    run = decode(files["metadata/run.json"])
    jobs = decode(files["metadata/jobs.json"])
    artifacts = decode(files["metadata/artifacts.json"])
    final_meta = decode(files["metadata/final-metadata.json"])
    audit.require(run["id"] == ORIGINAL_RUN["id"] and run["run_attempt"] == 1 and run["head_sha"] == ORIGINAL_ACTIVATION and
                  run["workflow_id"] == ORIGINAL_RUN["workflow_id"] and run["status"] == "completed" and run["conclusion"] == "success",
                  "Actual original successful native run unchanged")
    names = {f"shards (s{i:02d})" for i in range(24)} | {"assembly", "archive"}
    audit.require(jobs["total_count"] == len(jobs["jobs"]) == 26 and {j["name"] for j in jobs["jobs"]} == names and
                  all(j["status"] == "completed" and j["conclusion"] == "success" and j["run_id"] == ORIGINAL_RUN["id"] and
                      j["run_attempt"] == 1 and j["head_sha"] == ORIGINAL_ACTIVATION for j in jobs["jobs"]),
                  "All26 actual original shard/assembly/archive jobs")
    audit.require(artifacts["total_count"] == len(artifacts["artifacts"]) == 50 and len({x["id"] for x in artifacts["artifacts"]}) == 50,
                  "All50 actual original artifacts")
    amap = {row["name"]: row for row in artifacts["artifacts"]}
    index = decode(files["provenance/original-archive-index.json"])
    indexed = {row["artifact"]["name"]: row for row in index["raw_artifacts"]}
    audit.require(len(indexed) == len(index["raw_artifacts"]) == 25, "Exact25 original durable ZIPs")
    bindings = decode(files["provenance/archive-bindings.json"])
    # The driver writes this file as the same25-element list recorded in summary.
    audit.require(isinstance(bindings, list) and len(bindings) == 25 and bindings == summary["original_archive_bindings"],
                  "Complete archive bindings preserved identically in summary")
    by_role = {row["role"]: row for row in bindings}
    audit.require(set(by_role) == set(ROLES) and len(by_role) == len(bindings), "Exactly24shards plusfinal archive roles")
    total = 0
    for role in ROLES:
        row = by_role[role]
        name = ("e12846fulld2-final-receipt" if role == "final" else "e12846fulld2-receipt-" + role) + "-49250059132-1"
        original, actual = indexed[name], amap[name]
        audit.require(row["archive_commit"] == ORIGINAL_ARCHIVES and row["repository_path"] == original["path"] and
                      bound(row) == bound(original) and row["actual_git_object"] == original["git_blob"] and
                      row["materialized_sha256_verified"] is True and row["materialized_git_blob_verified"] is True,
                      "Original durable ZIP rehashed in hosted audit: " + role)
        audit.require(row["artifact"] == actual and actual["expired"] is False and
                      actual["size_in_bytes"] == row["bytes"] and actual["digest"] == "sha256:" + row["sha256"] and
                      actual["workflow_run"]["id"] == ORIGINAL_RUN["id"] and actual["workflow_run"]["head_sha"] == ORIGINAL_ACTIVATION,
                      "Original actual artifact identity matches durable ZIP: " + role)
        for key in ("id", "name", "size_in_bytes", "digest", "workflow_run"):
            audit.require(actual[key] == original["artifact"][key], "Historical/current original artifact metadata: " + role + ":" + key)
        if role != "final":
            audit.require(decode(files["metadata/" + role + "-artifact.json"]) == actual, "Exact original shard-reader metadata input: " + role)
        total += row["bytes"]
    audit.require(total == 254127728, "Exact254127728 original receipt ZIP bytes")
    audit.require(final_meta == {"run": run, "jobs": jobs, "artifacts": artifacts, "artifact": by_role["final"]["artifact"]},
                  "Final reader received exact four actual original metadata records")
    return by_role


def latest_scope_event(ledger_lines):
    """Read primary scope/status records, excluding incidental historical prose."""
    statuses = r"(?:CLAIMED_RECEIPT_ENGINEERING|CLAIMED|OPEN|PROVED_RELEASED|PROVED|RELEASED|TRANSFERRED(?:_[A-Z_]+)?|DEAD_END|MERGED|SUBMITTED|READY_FOR_PUBLISH|PUBLISHING)"
    event = r"(?P<status>" + statuses + r")(?P<owner>\([^\n]*?\))?"
    scope = re.escape(SCOPE) + r"(?![A-Za-z0-9_])"
    events = []
    for number, raw in enumerate(ledger_lines, 1):
        line = raw.strip().removeprefix("- ").replace("**", "").replace("`", "")
        match = None
        if line.startswith("|"):
            cells = [cell.strip() for cell in line.strip("|").split("|")]
            if len(cells) >= 2 and cells[0] == SCOPE:
                match = re.fullmatch(event, cells[1])
        if match is None:
            match = re.match(r"^" + event + r"\s*:\s*" + scope, line)
        if match is None:
            match = re.match(r"^" + scope + r"\s*(?:\||:|-)?\s*" + event, line)
        if match is not None:
            owners = re.findall(r"sess-[A-Za-z0-9-]+", match.group("owner") or "")
            events.append({"line_number": number, "text": raw, "status": match.group("status"),
                           "owner": owners[0] if len(owners) == 1 else None})
    if not events:
        raise ValueError("No primary scope/status event in complete preserved ledger")
    return events[-1]


def ownership(files, source, args, audit):
    audit.stage = "live start/finish ownership and preserved claim"
    claims = []
    times = []
    for phase in ("start", "finish"):
        prefix = "ownership/" + phase + "/"
        record = decode(files[prefix + "record.json"])
        claim_raw = files[prefix + "claim.json"]
        claim = decode(claim_raw)
        ledger_raw = files[prefix + "ledger.md"]
        ledger_lines = ledger_raw.decode().splitlines()
        audit.require(record["schema_version"] == 1 and record["phase"] == phase and record["repository"] == REPOSITORY and
                      record["branch"] == BRANCH and record["expected_claim_commit"] == CLAIM and record["session_id"] == SESSION and
                      record["scope"] == SCOPE and record["active"] is True and HEX40.fullmatch(record["observed_head"]),
                      "Live ownership record identity: " + phase)
        audit.require(bound(record["claim"]) == binding(claim_raw) and bound(record["ledger"]) == binding(ledger_raw),
                      "Complete live claim/ledger bytes: " + phase)
        audit.require(record["claim"]["path"] == PREFIX + "/claim.json" and record["ledger"]["path"] == "SWARM_STATE.md",
                      "Exact ownership source paths: " + phase)
        audit.require(claim["session_id"] == SESSION and claim["scope"] == SCOPE and claim["status"] == "CLAIMED_RECEIPT_ENGINEERING" and
                      claim["branch"] == BRANCH and claim["current_acceptance"] is False and claim["source_sorry_count"] == 0,
                      "Original active receipt-engineering claim: " + phase)
        latest = record["latest_explicit_scope_record"]
        n = latest["line_number"]
        actual_latest = latest_scope_event(ledger_lines)
        audit.require(type(n) is int and 1 <= n <= len(ledger_lines) and ledger_lines[n - 1] == latest["text"] and
                      latest["status"] in ("CLAIMED", "CLAIMED_RECEIPT_ENGINEERING") and latest["owner"] == SESSION and
                      latest == actual_latest,
                      "Exact latest explicit claim ledger line: " + phase)
        claims.append(claim_raw)
        times.append(time_value(record["observed_at_utc"]))
    audit.require(claims[0] == claims[1], "Same exact approved claim before and after audit")
    audit.require(source["ownership_claim"]["path"] == PREFIX + "/claim.json" and
                  bound(source["ownership_claim"]) == binding(claims[0]), "Live claim equals reviewed source-packet claim bytes")
    audit.require(times[0] <= times[1], "Ownership observations ordered")
    return times


def operations(files, audit):
    audit.stage = "actual read-only transport command records"
    recorded = decode(files["operations/commands.json"])
    commands = recorded["commands"]
    audit.require(recorded["schema_version"] == 1 and 0 < len(commands) < 1000 and
                  [row["number"] for row in commands] == list(range(len(commands))), "Complete ordered transport command log")
    labels = [row["label"] for row in commands]
    audit.require(len(set(labels)) == len(labels), "Unique transport command labels")
    git_operations = {"rev-parse", "fetch", "merge-base", "show", "cat-file", "ls-tree"}
    for row in commands:
        audit.require(type(row["exit_code"]) is int and row["exit_code"] == 0 and row["timed_out"] is False and
                      row["output_limit_exceeded"] is False and row["timeout_seconds"] > 0 and
                      0 <= row["elapsed_seconds"] <= row["timeout_seconds"] + 30, "Actual successful bounded transport command: " + row["label"])
        argv = row["argv"]
        audit.require(isinstance(argv, list) and len(argv) >= 2 and all(isinstance(s, str) for s in argv), "Transport argv list: " + row["label"])
        if argv[0] == "git":
            audit.require(len(argv) >= 4 and argv[1] == "-C" and argv[3] in git_operations,
                          "Only read-only Git operations: " + row["label"])
        else:
            audit.require(argv[:2] == ["gh", "api"] and "--method" not in argv and "-X" not in argv and
                          argv[-1].startswith("repos/" + REPOSITORY + "/actions/runs/49250059132"),
                          "Only original-run GET API operation: " + row["label"])
        bind_file(files, row["stderr"], audit, "transport stderr:" + row["label"])
        audit.require(("stdout" in row) != ("stdout_external" in row), "Exactly one transport stdout location: " + row["label"])
        if "stdout" in row:
            bind_file(files, row["stdout"], audit, "transport stdout:" + row["label"])
        else:
            entry = row["stdout_external"]
            audit.require(entry["uploaded"] is False and PurePosixPath(entry["path"]).is_absolute() and
                          type(entry["bytes"]) is int and entry["bytes"] >= 0 and HEX64.fullmatch(entry["sha256"]) and HEX40.fullmatch(entry["git_blob"]),
                          "Explicit omitted staging stdout body binding: " + row["label"])
    audit.require({"original-api-run", "original-api-jobs", "original-api-artifacts", "ownership-start-claim-bytes", "ownership-finish-claim-bytes",
                   "source-manifest", "actual-workflow", "final-checkout-head"} <= set(labels), "All required source/API/ownership transport records retained")
    return len(commands)


def invocation(files, summary, role, source_roles, args, audit, ownership_times):
    audit.stage = "actual fresh reader invocation/streams: " + role
    entry = summary["readers"][role]
    audit.require(set(entry) == {"report", "stdout", "stderr", "invocation"}, "Four actual invocation bindings: " + role)
    expected = {"report": "receipt-authentication.json", "stdout": "stdout.txt", "stderr": "stderr.txt", "invocation": "invocation.json"}
    content = {}
    for key, basename in expected.items():
        audit.require(entry[key]["path"] == "readers/" + role + "/" + basename, "Exact output path: " + role + ":" + key)
        content[key] = bind_file(files, entry[key], audit, role + ":" + key)
    inv, report = decode(content["invocation"]), decode(content["report"])
    audit.require(inv["schema_version"] == 1 and inv["role"] == role and type(inv["exit_code"]) is int and inv["exit_code"] == 0 and
                  inv["timed_out"] is False and inv["output_limit_exceeded"] is False and "launch_error" not in inv and
                  inv["timeout_seconds"] > 0 and 0 <= inv["elapsed_seconds"] <= inv["timeout_seconds"] + 30,
                  "Actual successful bounded reader process: " + role)
    started, finished = time_value(inv["started_at_utc"]), time_value(inv["finished_at_utc"])
    audit.require(ownership_times[0] <= started <= finished <= ownership_times[1], "Actual process lies within retained ownership interval: " + role)
    for key in ("stdout", "stderr", "report"):
        audit.require(inv[key] == entry[key], "Invocation-to-stream/report exact binding: " + role + ":" + key)
    audit.require(content["stderr"] == b"", "Reader successful stderr is empty: " + role)
    argv = inv["argv"]
    audit.require(isinstance(argv, list) and all(isinstance(x, str) for x in argv) and len(argv) >= 3 and
                  PurePosixPath(argv[0]).name in ("python3", "python") and argv[1] == "-I" and
                  PurePosixPath(inv["cwd"]).is_absolute(), "Actual isolated Python reader command: " + role)
    script_name = "authenticate_final_receipt.py" if role == "final" else "receipt-only-authenticator.py"
    audit.require(PurePosixPath(argv[2]).name == script_name and PurePosixPath(argv[2]).is_absolute(), "Reviewed reader script argument: " + role)
    args_list = argv[3:]
    switches = {"--require-pass"} if role == "final" else set()
    values = {}
    while args_list:
        key = args_list[0]
        args_list = args_list[1:]
        audit.require(key.startswith("--") and key not in values, "Unique reader option: " + role + ":" + key)
        if key in switches:
            values[key] = True
        else:
            audit.require(bool(args_list) and not args_list[0].startswith("--"), "Reader option value: " + role + ":" + key)
            values[key] = args_list[0]
            args_list = args_list[1:]
    options = {"--control-root", "--plan", "--archive", "--receipt", "--metadata", "--shard-reports", "--output", "--require-pass"} if role == "final" else {"--artifact", "--metadata", "--role", "--extract", "--output"}
    audit.require(set(values) == options, "Exact reviewed reader option set: " + role)
    audit.require(values["--output"].endswith("/readers/" + role + "/receipt-authentication.json"), "Reader writes the retained exact report: " + role)
    if role != "final":
        audit.require(values["--role"] == role and values["--metadata"].endswith("/metadata/" + role + "-artifact.json"),
                      "Original shard reader exact role/metadata arguments: " + role)
    else:
        audit.require(values["--require-pass"] is True and values["--metadata"].endswith("/metadata/final-metadata.json") and
                      values["--shard-reports"].endswith("/readers"), "Final reader requires pass and consumes actual retained cohort")
    lines = content["stdout"].decode().splitlines()
    audit.require(len(lines) == 1, "Single original reader result line: " + role)
    out = decode(lines[0])
    audit.require(out["report"] == binding(content["report"]) and out["status"] == report["status"], "Actual stdout reports exact report bytes/status: " + role)
    if role == "final":
        audit.require(out["complete"] is True and out["exit_code"] == 0 and report["argv"] == argv[2:],
                      "Final actual stdout and recorded reader argv agree with successful invocation")
    return report, inv, out


def authenticate(args, audit):
    for text, pattern, label in ((args.activation_commit, HEX40, "activation"), (args.source_commit, HEX40, "source commit"),
                                 (args.manifest_sha256, HEX64, "manifest digest"), (args.workflow_sha256, HEX64, "workflow digest")):
        audit.require(pattern.fullmatch(text) is not None, "Exact expected " + label + " syntax")
    files, archive_binding, zip_summary = zip_data(args.archive, audit)
    audit.partial.update(archive=archive_binding, zip=zip_summary)
    actual = decode(Path(args.metadata).read_bytes())
    run, job = bind_new_actions(actual, args, archive_binding, audit)
    manifest, source, roles, plan, controls, context = manifest_and_sources(files, args, audit)
    audit.require(context["run_id"] == run["id"] and context["run_attempt"] == 1, "Hosted provenance matches actual new run")
    summary = decode(files["audit-summary.json"])
    audit.require(summary["status"] == SUMMARY_STATUS and summary["complete"] is True and summary["session_id"] == SESSION and
                  summary["scope"] == SCOPE and summary["claim_commit"] == CLAIM and summary["audit_activation_commit"] == args.activation_commit,
                  "Complete summary exact claimed scope/activation")
    audit.require(summary["original_run"] == ORIGINAL_RUN and summary["original_source_commit"] == ORIGINAL_SOURCE and
                  summary["counts"] == COUNTS and summary["object_body_reauthentication_performed_locally"] is False,
                  "Exact original proof totals and omitted-body boundary")
    audit.require(bind_file(files, summary["source_control_manifest"], audit, "summary source manifest") == Path(args.source_manifest).read_bytes(),
                  "Summary source-manifest binding")
    audit.require(binding(bind_file(files, summary["prepared_workflow"], audit, "summary workflow"))["sha256"] == args.workflow_sha256,
                  "Summary actual workflow binding")
    audit.require(set(summary["readers"]) == set(ROLES), "Exactly25 freshly authenticated original receipt reports")
    archives = original_metadata_and_archives(files, summary, audit)
    ownership_times = ownership(files, source, args, audit)
    audit.require(time_value(job["started_at"]) <= ownership_times[0] <= ownership_times[1] <= time_value(job["completed_at"]),
                  "Ownership interval lies inside actual audit job")
    transport_commands = operations(files, audit)
    reports, invocations = {}, []
    observed_leaf_ids, proof_pairs, axiom_reports = [], 0, 0
    for role in ROLES:
        report, inv, stdout = invocation(files, summary, role, roles, args, audit, ownership_times)
        reports[role] = report
        invocations.append({"role": role, "invocation": binding(files["readers/" + role + "/invocation.json"]),
                            "report": binding(files["readers/" + role + "/receipt-authentication.json"]),
                            "exit_code": inv["exit_code"], "elapsed_seconds": inv["elapsed_seconds"]})
        audit.require(report["original_zip"] == bound(archives[role]), "Reader original ZIP equals exact durable Git bytes: " + role)
        if role != "final":
            expected_leaves = plan["shards"][int(role[1:])]["leaf_ids"]
            proof = report["strict_proof_authentication"]
            audit.require(report["status"] == "SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED" and report["shard_id"] == role and
                          report["leaf_ids"] == expected_leaves and report["leaves"] == len(expected_leaves) == 53 and
                          report["local_auditor"] == SHARD_READER and report["plan"] == PLAN,
                          "Exact unchanged original shard reader/source/coverage: " + role)
            audit.require(report["artifact"] == archives[role]["artifact"] and report["metadata"] == binding(files["metadata/" + role + "-artifact.json"]),
                          "Shard report binds actual metadata input: " + role)
            audit.require(proof["strict_compile_kernel_pairs"] == 68 and proof["named_axiom_targets"] == 404 and
                          proof["source_commit"] == ORIGINAL_SOURCE and proof["source_tree"] == ORIGINAL_TREE,
                          "Exact original strict/native/named source gates: " + role)
            audit.require(report["object_body_reauthentication_performed_locally"] is False and report["original_D2_donor_proved"] is False and
                          report["full_Erdos128_proved"] is False and report["registered_stock_verdict"] is None,
                          "Original conditional shard scope retained: " + role)
            loaded = report["actually_imported_parsers_match_frozen_plan"]
            audit.require(len(loaded) == 5 and {p["module"] for p in loaded} == {"bundles", "common", "schema", "contracts", "run"} and
                          all(bound(row) == controls[row["path"]] for row in loaded), "Actual original loaded parser closure: " + role)
            audit.require(stdout["shard"] == role and stdout["leaves"] == 53 and stdout["strict_compile_kernel_pairs"] == 68 and
                          stdout["named_axiom_targets"] == 404, "Original actual shard stdout gate counts: " + role)
            observed_leaf_ids.extend(report["leaf_ids"])
            proof_pairs += proof["strict_compile_kernel_pairs"]
            axiom_reports += proof["named_axiom_targets"]
    final = reports["final"]
    audit.stage = "complete final original donor/row receipt acceptance and exact limits"
    audit.require(final["status"] == FINAL_STATUS and final["complete"] is True and final["exit_code"] == 0 and
                  final["require_pass_requested"] is True and final["reader"] == bound(roles["final_reader"]), "Actual frozen final reader success")
    audit.require(final["checked_count"] == len(final["checks"]) > 0 and final["failed_checks"] == [] and
                  all(check["passed"] is True for check in final["checks"]), "Every retained final reader check passed")
    audit.require(final["counts"] == COUNTS and final["source_commit"] == ORIGINAL_SOURCE and final["source_tree"] == ORIGINAL_TREE and
                  final["plan"] == PLAN and final["metadata"] == binding(files["metadata/final-metadata.json"]),
                  "Exact final original source/metadata/counts")
    audit.require(bound(final["final_literal_contract"]) == CONTRACT and len(final["final_literal_contract"]["theorems"]) == 5 and
                  set(final["allowed_axioms"]) == set(AXIOMS), "Exact five original theorem contracts and standard axioms")
    for key in ("original_d2_donor_receipt_authenticated", "original_rows_1_4_receipt_authenticated",
                "original_same_run_object_body_authentication_record_reconciled", "original_48_zip_download_member_metadata_reconciled"):
        audit.require(final[key] is True, "Final original receipt scope complete: " + key)
    for key in ("new_lean_or_kernel_execution", "archive_code_executed", "new_object_body_reauthentication", "new_object_header_validation",
                "new_full_runtime_archive_or_binary_body_rehash", "full_Erdos128_proved", "registered_H2_proved", "upstream_submission_or_merge"):
        audit.require(final[key] is False, "Exact original-only acceptance boundary: " + key)
    audit.require(final["registered_stock_verdict"] is None and len(final["shard_reports"]) == 24 and
                  len(final["imported_metadata_union"]) == 1286 and len(final["original_download_metadata_inventories"]) == 48,
                  "Exact imported union/download scope and absent stock acceptance")
    # Final report rows bind the24 exact fresh shard-report files, not old audit summaries.
    final_rows = {row["shard_id"]: row for row in final["shard_reports"]}
    audit.require(set(final_rows) == set(ROLES[:-1]), "Final reader's complete actual shard cohort")
    for role in ROLES[:-1]:
        row = final_rows[role]
        audit.require(row["report"] == binding(files["readers/" + role + "/receipt-authentication.json"]),
                      "Final reader binds this fresh shard report: " + role)
    audit.require(sorted(observed_leaf_ids) == list(range(1272)) and len(observed_leaf_ids) == 1272 and
                  proof_pairs + 44 == 1676 and axiom_reports + 1314 == 11010, "Independent whole-run leaf/pair/report totals")
    audit.require(binding(Path(args.source_manifest).read_bytes())["sha256"] == args.manifest_sha256,
                  "Reviewed source manifest unchanged after reading")
    return {"status": SUCCESS_STATUS, "complete": True, "source_packet_commit": args.source_commit,
            "audit_activation_commit": args.activation_commit, "source_control_manifest": binding(Path(args.source_manifest).read_bytes()),
            "workflow_sha256": args.workflow_sha256, "actual_run": {"id": run["id"], "attempt": 1, "workflow_id": run["workflow_id"],
            "job_id": job["id"], "head_sha": run["head_sha"], "status": run["status"], "conclusion": run["conclusion"]},
            "actual_metadata": binding(Path(args.metadata).read_bytes()), "artifact": actual["artifact"], "original_output_zip": archive_binding,
            "zip_inventory": zip_summary, "complete_output_file_bindings": [{"path": p, **binding(files[p])} for p in sorted(files)],
            "original_run": ORIGINAL_RUN, "original_source_commit": ORIGINAL_SOURCE, "original_source_tree": ORIGINAL_TREE,
            "original_receipt_archive_commit": ORIGINAL_ARCHIVES, "original_archive_bindings": list(archives.values()),
            "counts": COUNTS, "reader_invocations": invocations, "final_receipt_report": binding(files["readers/final/receipt-authentication.json"]),
            "transport_commands": transport_commands,
            "original_d2_donor_receipts_authenticated": True, "original_rows_1_4_receipts_authenticated": True,
            "new_lean_or_kernel_execution": False, "archive_code_executed": False, "new_object_body_reauthentication": False,
            "original_native_object_body_authentication_record_reconciled": True, "full_Erdos128_proved": False,
            "registered_H2_proved": False, "stock_verdict": None, "upstream_submission_or_merge": False,
            "credit": "Original46fb/inherited mathematical and native proof authors;941d provenance;026b receipt audit only."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "metadata", "source-manifest", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    for name in ("manifest-sha256", "source-commit", "activation-commit", "workflow-sha256"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--require-pass", action="store_true")
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        raise FileExistsError("Refusing to overwrite an audit authentication report")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    audit = Audit()
    report = {"schema_version": 1, "session_id": SESSION, "scope": SCOPE, "started_at_utc": utc(),
              "status": "REJECTED_HOSTED_ORIGINAL_D2_RECEIPT_AUDIT", "complete": False,
              "reader": binding(Path(__file__).read_bytes()), "argv": sys.argv, "require_pass_requested": args.require_pass,
              "new_lean_or_kernel_execution": False, "archive_code_executed": False, "new_object_body_reauthentication": False,
              "full_Erdos128_proved": False, "registered_H2_proved": False, "stock_verdict": None}
    start = time.monotonic()
    exit_code = 1
    try:
        report.update(authenticate(args, audit))
        exit_code = 0
    except Exception as error:
        report["error"] = {"type": type(error).__name__, "message": str(error), "stage": audit.stage, "traceback": traceback.format_exc()}
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
    report.update(ended_at_utc=utc(), elapsed_seconds=time.monotonic() - start, exit_code=exit_code,
                  checked_count=len(audit.checks), checks=audit.checks, failed_checks=[c for c in audit.checks if not c["passed"]],
                  partial_observations=audit.partial)
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    with args.output.open("xb") as output:
        output.write(raw)
    print(json.dumps({"status": report["status"], "complete": report["complete"], "exit_code": exit_code,
                      "checks": len(audit.checks), "report": binding(raw)}, sort_keys=True))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
