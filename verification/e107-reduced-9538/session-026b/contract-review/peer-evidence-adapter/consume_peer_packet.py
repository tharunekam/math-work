#!/usr/bin/env python3
"""Consume one source-bound small E107 peer receipt; never run archived code.

Exit 0: eligible evidence for the two owned scopes, without releasing claims.
Exit 2: the exact preserved peer refusal was authenticated, with no eligibility.
Exit 1: malformed, unsupported, incomplete, or inconsistently bound evidence.

The proposed repaired reader is source-reviewed, not presumed executed. A future
success still requires actual terminal API metadata, exact Git control bytes,
the original native result, and the complete retained receipt inventories.
"""
import argparse
import base64
import gzip
import hashlib
import io
import json
import math
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
REPOSITORY = "tharunekam/math-work"
BASE = "verification/e107-reduced-9538/session-1754/root-group-gate/artifact-auth-v2/"
WORKFLOW = ".github/workflows/e107-root-group-artifact-auth-1754.yml"
WORKFLOW_ID = 453251934
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
ADAPTER_SHA = "ed022d7ad399271c6b53e5f72e027f702e72686430f8123796d65dc0544e2fa1"
TEMPLATE_SHA = "a7c82577adf05a6c7dd704955b6fbee11734ed460c819a67a20a36d2a7fe69cb"
COMPACT_SHA = "27acef12b613e0cd7984246571708eac456546dbe4bbdaf6ebaaeaabfbaa061f"
BASE_REQUEST_SHA = "511b1c54934d1586e0ada6de5d26c2e0b01d4663767398e41c4c1b6c21a9bad1"
BASE_WORKFLOW_SHA = "2f4026de4896f2fff9a9f345e7f63ee096d17f62487e748b970752958ef16c06"
WRAPPER_SHA = "3b3e486f04c5b19a19522caa3af16f5183bc599d482c3c8c1d035a00edd753d5"
FAILED_READER_SHA = "891d4e0a58cce6f67f367ef2f52aed83e502d776aefa17d670b301e662dd847c"
SUCCESS_READER = {"bytes": 43971,
    "sha256": "94d8617db548cd4a1b5be091d23810399ccf25d25916e1ebd74943a8b131cc3f",
    "git_blob": "940ca8ead7127daacd1f3d80eb91359516a2d6d9"}
NATIVE_RESULT_SHA = "9c627b70958a77207b9138f5ba9a25df0914177bb70189acb211f78d2f58a070"
ROOT = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R2"
TARGET = "OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2"
GROUPS = [0, 163, 256, 366, 376, 434, 512, 657, 716, 768, 883]
FLAGS = ["--root=.", "-j1", "-M24000", "-DElab.async=false",
         "-DwarningAsError=true", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
SUFFIXES = {".json", ".lean", ".py", ".yml", ".yaml", ".md", ".txt", ".tsv", ".stdout", ".stderr"}
MiB = 1024 * 1024
CHECKS = []


def need(value, label):
    CHECKS.append({"check": label, "passed": bool(value)})
    if not value:
        raise ValueError(label)


def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fields(value):
    return {k: value[k] for k in ("bytes", "sha256", "git_blob")}


def parse(data):
    def pairs(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError("Duplicate JSON key: " + key)
            result[key] = value
        return result
    def bad_constant(value):
        raise ValueError("Non-finite JSON constant: " + value)
    return json.loads(data, object_pairs_hook=pairs, parse_constant=bad_constant)


def pinned(path, digest):
    data = path.read_bytes()
    need(fp(data)["sha256"] == digest, "Pinned local input: " + path.name)
    return data


def safe_name(name, directory=False):
    p = PurePosixPath(name)
    need(bool(name) and not p.is_absolute() and ".." not in p.parts and "\\" not in name
         and "\0" not in name and str(p) == name.removesuffix("/")
         and (directory or not name.endswith("/")), "Safe relative member: " + name)
    return p


def git_read(repo, head, path):
    need(re.fullmatch(r"[0-9a-f]{40}", head) is not None, "Exact Git commit identifier")
    safe_name(path)
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), "show", head + ":" + path],
                            capture_output=True, timeout=60, check=False)
    need(result.returncode == 0 and result.stderr == b"", "Immutable Git bytes: " + path)
    return result.stdout


def packet_read(path, expected):
    data = path.read_bytes()
    need(len(data) == expected["size_in_bytes"] and "sha256:" + fp(data)["sha256"] == expected["digest"],
         "Actual small receipt matches API size and digest")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        need(0 < len(names) < 20000 and len(names) == len(set(names)), "Unique bounded receipt inventory")
        need(sum(i.file_size for i in infos) <= 512 * MiB, "Bounded total receipt payload")
        packet = {}
        for info in infos:
            safe_name(info.filename)
            need(info.orig_filename == info.filename and not info.is_dir()
                 and not stat.S_ISLNK(info.external_attr >> 16) and not (info.flag_bits & 1)
                 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                 and info.file_size <= 64 * MiB, "Regular bounded receipt member: " + info.filename)
            raw = archive.read(info)
            need(len(raw) == info.file_size, "Complete CRC-checked member: " + info.filename)
            packet[info.filename] = raw
    return packet, fp(data)


def decompress_json(data):
    with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
        raw = stream.read(128 * MiB + 1)
        need(len(raw) <= 128 * MiB and stream.read(1) == b"", "Bounded complete gzip payload")
    return parse(raw), raw


def exact_bool_fields(value, expected, label):
    for key, wanted in expected.items():
        if type(wanted) is bool or wanted is None:
            need(value.get(key) is wanted, label + ": " + key)
        else:
            need(type(value.get(key)) is type(wanted) and value[key] == wanted, label + ": " + key)


def verify_source_fetches(packet, request, host):
    need(len(request["sources"]) == len(host["source_fetches"]) == 24, "Exactly 24 original source bindings")
    sources, accounted = {}, set()
    for i, (source, fetch) in enumerate(zip(request["sources"], host["source_fetches"])):
        name = f"source-api/{i:02d}.json"
        api = parse(packet[name])
        raw = base64.b64decode("".join(api["content"].split()), validate=True)
        need(api["type"] == "file" and api["encoding"] == "base64" and api["sha"] == source["git_blob"]
             and api["path"] == source["repository_path"] and fp(raw) == fields(source), "Immutable API source: " + str(i))
        need(fetch == dict(source, api_response=fp(packet[name])), "Actual raw source API receipt: " + str(i))
        dest = source["destination"]
        safe_name(dest)
        need(dest not in sources, "Unique fetched source destination")
        retained = ("authenticated-text/external-closure-sources/" + dest.removeprefix("closure-sources/")
                    if dest.startswith("closure-sources/") else "authenticated-text/external-sources/" + dest)
        need(packet[retained] == raw, "Retained immutable source: " + dest)
        accounted.update((name, retained))
        sources[dest] = raw
    return sources, accounted


def verify_inventory(packet, spec, label, prefix, inner=False):
    packed_path = "authenticated-text/inventories/" + label + ".json.gz"
    need(PurePosixPath(spec["file"]).name == label + ".json.gz"
         and fp(packet[packed_path]) == spec["compressed_inventory"], "Complete inventory gzip identity: " + label)
    rows, raw = decompress_json(packet[packed_path])
    need(fp(raw) == spec["uncompressed_inventory"] and type(spec["members"]) is int
         and len(rows) == spec["members"], "Full inventory count and original bytes: " + label)
    inventory, retained = {}, {packed_path}
    for row in rows:
        name = row["path"]
        safe_name(name, row["directory"])
        need(name not in inventory and type(row["directory"]) is bool
             and type(row["bytes"]) is int and row["bytes"] >= 0
             and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None
             and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"]) is not None
             and re.fullmatch(r"[0-9a-f]{8}", row["crc32"]) is not None
             and row["compression_method"] in (0, 8), "Well-formed unique full inventory row: " + label)
        inventory[name] = row
        if row["directory"] or not name.startswith(prefix):
            continue
        rel = name[len(prefix):]
        wanted = (rel in ("summary.json", "runtime.json", "SHA256SUMS") or
                  rel.startswith(("raw/", "stock/", "provenance/", "setup/"))) if inner else PurePosixPath(rel).suffix in SUFFIXES
        if wanted:
            target = "authenticated-text/" + (label if inner else "outer") + "/" + rel
            need(fp(packet[target]) == fields(row), "Retained original payload: " + label + "/" + rel)
            packet[target].decode("utf-8")
            retained.add(target)
    return inventory, retained


def check_family(inventory, base, objects):
    stem = PurePosixPath(base).name
    allowed = {stem + suffix for suffix in (".olean", ".olean.private", ".olean.server")}
    allowed |= {n + ".hash" for n in list(allowed)}
    need(stem + ".olean" in objects and set(objects) <= allowed
         and all(n[:-5] in objects for n in objects if n.endswith(".hash")), "Complete legal native family: " + base)
    parent = str(PurePosixPath(base).parent)
    expected = {parent + "/" + name for name in objects}
    actual = {name for name in inventory if str(PurePosixPath(name).parent) == parent
              and PurePosixPath(name).name.startswith(stem + ".olean")}
    need(actual == expected and not any(base + s in inventory for s in (".ir", ".ir.sig", ".ir.hash", ".ir.sig.hash")),
         "Exact full family without adjacent IR: " + base)
    for name, value in objects.items():
        need(fields(inventory[parent + "/" + name]) == fields(value), "Native family payload digest: " + base + "/" + name)
    return expected


def literal_audit(request):
    quadrants, assembly = request["quadrants"], request["assembly"]
    names = [ROOT + ".main"] + [q["theorem"] for q in quadrants] + [assembly["theorem"]]
    examples = [(" → ".join([q["target"] for q in quadrants] + [TARGET]), ROOT + ".main")]
    examples += [(q["target"], q["theorem"]) for q in quadrants] + [(TARGET, assembly["theorem"])]
    lines = ["import " + assembly["module"], "",
             "/-! Exact registered H2 contracts; sess-20261214-0557-1754. -/", ""]
    lines += ["example : " + ty + " := " + name for ty, name in examples] + [""]
    for name in names:
        lines += ["#check " + name, "#print axioms " + name]
    return names, ("\n".join(lines) + "\n").encode()


def consume(args, report):
    adapter = parse(pinned(HERE / "PEER_FULL_AUTH_ADAPTER_PENDING.json", ADAPTER_SHA))
    template = parse(pinned(HERE.parent / "Q1_Q2_COMPLETION_PENDING.json", TEMPLATE_SHA))
    compact = parse(pinned(HERE.parent / "v2-compact-authentication.json", COMPACT_SHA))
    baseline_request = parse(pinned(HERE / "request.json", BASE_REQUEST_SHA))
    baseline_workflow = pinned(HERE / "workflow.yml", BASE_WORKFLOW_SHA)
    need(template["claims_released"] is False and template["template_only"] is True,
         "Original pending completion record remains unchanged")
    run, jobs, artifacts = [parse((args.metadata / n).read_bytes()) for n in ("run.json", "jobs.json", "artifacts.json")]
    need(run["id"] == args.run_id and run["head_sha"] == args.head and run["run_attempt"] == args.attempt
         and run["workflow_id"] == WORKFLOW_ID and run["path"] == WORKFLOW
         and run["repository"]["full_name"] == REPOSITORY and run["head_branch"] == BRANCH
         and run["status"] == "completed" and run["conclusion"] in ("success", "failure"), "Exact actual terminal authentication run")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1, "Complete sole authentication job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == args.job_id and job["run_id"] == args.run_id and job["head_sha"] == args.head
         and job["run_attempt"] == args.attempt and job["status"] == "completed"
         and job["conclusion"] == run["conclusion"] and job["name"] == "authenticate-original", "Exact actual terminal authentication job")
    need(artifacts["total_count"] == len(artifacts["artifacts"]) and artifacts["total_count"] <= 100, "Complete authentication artifact page")
    selected = [a for a in artifacts["artifacts"] if a["id"] == args.artifact_id]
    need(len(selected) == 1, "Unique bound receipt artifact")
    artifact = selected[0]
    need(artifact["name"] == f"e107-root-artifact-auth-1754-proof49248379289-{args.run_id}-{args.attempt}"
         and artifact["workflow_run"]["id"] == args.run_id and artifact["workflow_run"]["head_sha"] == args.head
         and artifact["expired"] is False and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]) is not None,
         "Exact hosted receipt API binding")
    packet, archive_identity = packet_read(args.packet, artifact)
    report.update(authentication_run={"run_id": args.run_id, "attempt": args.attempt, "job_id": args.job_id,
        "head_sha": args.head, "workflow_id": WORKFLOW_ID, "conclusion": run["conclusion"]},
        receipt_artifact={"id": args.artifact_id, "members": len(packet), **archive_identity},
        actual_metadata={n: fp((args.metadata / n).read_bytes()) for n in ("run.json", "jobs.json", "artifacts.json")})
    host, audit, command, request = [parse(packet[n]) for n in (
        "hosted-authentication.json", "independent-audit.json", "reader-command.json", "executed-controls/request.json")]
    control_names = ("request.json", "audit_artifact.py", "hosted-run.py", "workflow.yml")
    for name in control_names:
        raw = packet["executed-controls/" + name]
        need(raw == git_read(args.repository, args.head, BASE + name) and fp(raw) == host["controls"][name],
             "Actual committed executed control: " + name)
    need(packet["context/executed-workflow.yml"] == packet["executed-controls/workflow.yml"]
         == git_read(args.repository, args.head, WORKFLOW), "Actual workflow equals its committed control template")
    reader_identity = fp(packet["executed-controls/audit_artifact.py"])
    failed_reader = reader_identity["sha256"] == FAILED_READER_SHA
    need(failed_reader or reader_identity == SUCCESS_READER, "Reader is exact reviewed failed or repaired source")
    expected_request = dict(baseline_request)
    if not failed_reader:
        expected_request["reader"] = dict(SUCCESS_READER, path="audit_artifact.py")
    need(request == expected_request, "Reader pin is the sole permitted request change")
    expected_workflow = baseline_workflow.replace(FAILED_READER_SHA.encode(), reader_identity["sha256"].encode())
    need(packet["executed-controls/workflow.yml"] == expected_workflow
         and fp(packet["executed-controls/hosted-run.py"])["sha256"] == WRAPPER_SHA,
         "Only reviewed reader pin changed in workflow; wrapper is unchanged")
    need(request["proof"] == host["proof"] == adapter["original_native_proof"]
         and request["artifact"] == host["artifact"] == adapter["original_full_artifact"], "Original proof and full artifact are unchanged")
    need(audit["reader"] == reader_identity == fields(request["reader"]), "Actual reader self identity")
    context = host["authentication_run"]
    expected_context = {"GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(args.run_id),
        "GITHUB_RUN_ATTEMPT": str(args.attempt), "GITHUB_SHA": args.head, "GITHUB_WORKFLOW_SHA": args.head,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH}
    need(context == expected_context, "Hosted context equals independently supplied actual metadata")
    exact_bool_fields(host, {k: False for k in ("new_lean_execution", "runtime_bootstrap_executed",
        "proof_job_launched", "publication_performed", "upstream_official_checked")}, "Honest hosted boundary")
    full = adapter["original_full_artifact"]
    need(host["download"] == {"bytes": full["bytes"], "sha256": full["sha256"], "github_token_forwarded_to_artifact_host": False},
         "Actual hosted full download matches original artifact")
    cwd = "/home/runner/work/_temp/e107-root-artifact-auth-1754"
    reader_path = "/home/runner/work/math-work/math-work/controls/" + BASE + "audit_artifact.py"
    argv = ["/usr/bin/python3", reader_path, cwd + "/inputs/original-proof.zip", "--metadata", cwd + "/evidence/actual-proof-api",
            "--sources", cwd + "/inputs/sources", "--report", cwd + "/evidence/independent-audit.json",
            "--text-output", cwd + "/evidence/authenticated-text"]
    need(command == host["reader_execution"] and command["argv"] == argv and command["cwd"] == cwd
         and command["completed"] is True and math.isfinite(command["seconds"]) and 0 <= command["seconds"] <= 1801,
         "Actual completed bound reader invocation")
    need(audit["argv"] == argv[1:], "Reader argv matches wrapper receipt")
    for stream in ("stdout", "stderr"):
        need(fp(packet["reader." + stream]) == command[stream], "Bound raw reader stream: " + stream)
    need(packet["reader.stderr"] == packet["hosted-driver.stderr"] == b"", "Actual reader and wrapper stderr are empty")
    need(parse(packet["reader.stdout"]) == {k: audit[k] for k in ("checks", "complete", "failed_checks", "failure", "status")}
         and parse(packet["hosted-driver.stdout"]) == {k: host[k] for k in ("complete", "failure", "status")}, "Actual stdout equals saved reports")
    need(fp(packet["authenticated-text/checks.json.gz"]) == audit["checks_log"], "Actual compressed reader check log")
    checks, _ = decompress_json(packet["authenticated-text/checks.json.gz"])
    need(type(audit["checks"]) is int and len(checks) == audit["checks"]
         and all(set(c) == {"check", "passed"} and type(c["passed"]) is bool for c in checks)
         and sum(c["passed"] is False for c in checks) == audit["failed_checks"], "Complete actual reader check log and result count")
    proof = request["proof"]
    for key in ("run_id", "attempt", "job_id", "workflow_id", "head_sha"):
        need(audit[key] == proof[key], "Reader original proof identity: " + key)
    need(audit["artifact_id"] == full["id"] and audit["artifact"]["bytes"] == full["bytes"]
         and audit["artifact"]["sha256"] == full["sha256"], "Reader original complete artifact identity")
    original_run, original_jobs, original_artifacts, original_artifact = [parse(packet["actual-proof-api/" + n])
        for n in ("run.json", "jobs.json", "artifacts.json", "artifact.json")]
    need(original_run["id"] == proof["run_id"] and original_run["head_sha"] == proof["head_sha"]
         and original_run["run_attempt"] == 1 and original_run["status"] == "completed"
         and original_run["conclusion"] == "success" and original_run["workflow_id"] == proof["workflow_id"]
         and original_run["repository"]["full_name"] == REPOSITORY and original_run["path"] == proof["workflow_path"],
         "Original native run remains the exact success")
    need(original_jobs["total_count"] == len(original_jobs["jobs"]) == 1, "Original sole native job inventory")
    original_job = original_jobs["jobs"][0]
    need(original_job["id"] == proof["job_id"] and original_job["run_id"] == proof["run_id"]
         and original_job["head_sha"] == proof["head_sha"] and original_job["conclusion"] == "success", "Original actual native job")
    need(original_artifacts["total_count"] == len(original_artifacts["artifacts"]) <= 100
         and [a for a in original_artifacts["artifacts"] if a["id"] == full["id"]] == [original_artifact]
         and original_artifact["size_in_bytes"] == full["bytes"] and original_artifact["digest"] == "sha256:" + full["sha256"]
         and original_artifact["workflow_run"]["id"] == proof["run_id"]
         and original_artifact["workflow_run"]["head_sha"] == proof["head_sha"], "Original full archive API binding")
    for name in ("run.json", "jobs.json", "artifact.json"):
        need(packet["actual-proof-api/" + name] == packet["authenticated-text/metadata/" + name]
             and fp(packet["actual-proof-api/" + name]) == audit["metadata"][name], "Actual original metadata bytes: " + name)
    sources, accounted = verify_source_fetches(packet, request, host)
    accounted |= {"actual-proof-api/" + n for n in ("run.json", "jobs.json", "artifacts.json", "artifact.json")}
    accounted |= {"executed-controls/" + n for n in control_names}
    accounted |= {"authenticated-text/metadata/" + n for n in ("run.json", "jobs.json", "artifact.json")}
    accounted |= {"context/executed-workflow.yml", "hosted-authentication.json", "independent-audit.json", "reader-command.json",
                  "reader.stdout", "reader.stderr", "hosted-driver.stdout", "hosted-driver.stderr", "authenticated-text/checks.json.gz"}
    report.update(controls=host["controls"], reader_execution=command,
        reader_report=fp(packet["independent-audit.json"]), wrapper_report=fp(packet["hosted-authentication.json"]),
        original_proof=proof, original_artifact=full, original_native_run_successful=True)
    if failed_reader:
        failed = adapter["known_failed_peer_authentication"]
        need(args.head == failed["head_sha"] and args.run_id == failed["run_id"] and args.job_id == failed["job_id"]
             and args.artifact_id == failed["artifact_id"] and archive_identity == failed["artifact"], "Exact preserved refusal fixture identity")
        need(run["conclusion"] == "failure" and command["exit_code"] == 1 and host["complete"] is False
             and host["artifact_authentication_succeeded"] is False and audit["complete"] is False
             and audit["registered_H2_native_proved"] is False and audit["groups"] == []
             and audit["failure"] == failed["failure"] and audit["failed_checks"] == 1,
             "Actual peer refusal cannot produce completion eligibility")
        need(set(packet) == accounted and fp(packet["independent-audit.json"]) == failed["receipt_files"]["independent-audit.json"],
             "Complete preserved failure receipt inventory and original report")
        report.update(receipt_authenticated=True, status="AUTHENTICATED_PEER_REFUSAL", peer_failure=audit["failure"])
        return 2
    need(run["conclusion"] == "success" and command["exit_code"] == 0, "Actual successful hosted reader and workflow")
    steps = {s["name"]: s for s in job["steps"]}
    for name in ("Authenticate the actual existing native artifact with Python only",
                 "Preserve actual authentication output and executing workflow",
                 "Retain complete authentication reports and textual evidence"):
        need(steps[name]["conclusion"] == "success", "Successful actual authentication step: " + name)
    expected_host = {k: v for k, v in adapter["required_future_wrapper_report"].items() if not k.startswith("reader_execution_")}
    exact_bool_fields(host, expected_host, "Required wrapper verdict")
    need(host["independent_audit"] == fp(packet["independent-audit.json"]), "Wrapper binds actual successful reader report")
    projected = {"artifact_bytes", "artifact_sha256", "ordered_original_groups"}
    expected_audit = {k: v for k, v in adapter["required_future_peer_report"].items() if k not in projected}
    exact_bool_fields(audit, expected_audit, "Required independent full-auth verdict")
    need([g["group"] for g in audit["groups"]] == GROUPS and audit["result_zip_prefix"] == "", "Exact active root and original ordered group cohort")
    native_bytes = packet["authenticated-text/outer/native-result/result.json"]
    need(fp(native_bytes)["sha256"] == NATIVE_RESULT_SHA and fp(native_bytes) == audit["actual_result"],
         "Same original native result already independently authenticated from compact evidence")
    native = parse(native_bytes)
    original = parse(sources["request.json"])
    names, literal = literal_audit(original)
    need(literal == sources["closure-sources/E107RegisteredH2Audit1754.lean"], "Six independently reconstructed literal contracts")
    need(audit["public_axiom_reports"] == compact["native_transcript"]["named_axiom_reports"]
         and [r["name"] for r in audit["public_axiom_reports"]] == names, "Same six ordered standard-only named axiom reports")
    for item in audit["public_axiom_reports"]:
        need(set(item["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}, "Only approved foundational axioms")
    for scope in template["scopes"]:
        raw = sources["closure-sources/" + scope["module"] + ".lean"]
        need(fp(raw) == fields(scope["source"]) and scope["exact_type"] in literal.decode()
             and scope["additional_premises"] == 0, "Unchanged owned theorem source and exact literal type: " + scope["claim"])
    outer, retained = verify_inventory(packet, audit["outer_inventory"], "root", "")
    accounted |= retained
    need(len(retained) - 1 == audit["retained_outer_text_files"], "Exact retained outer text count")
    for anchor in ("native-result/result.json", "file-index.json", "context/run.json"):
        need(anchor in outer and outer[anchor]["directory"] is False, "Exact ordinary active top-level anchor: " + anchor)
    file_index = parse(packet["authenticated-text/outer/file-index.json"])
    indexed = {r["path"]: r for r in file_index}
    need(len(indexed) == len(file_index) and set(indexed) == {n for n, r in outer.items() if not r["directory"]} - {"file-index.json"},
         "Full original index preserves all current and historical files")
    for name, row in indexed.items():
        need(row["bytes"] == outer[name]["bytes"] and row["sha256"] == outer[name]["sha256"], "Full indexed original payload: " + name)
    graph = {r["module"]: r for r in parse(sources["inputs/source-graph.json"])["modules"]}
    chosen, import_records = {}, {}
    for provider, group in zip(original["groups"], audit["groups"]):
        g = provider["group"]
        need(group["artifact"] == provider["artifact"] and group["acceptance_report"] == provider["acceptance_report"], "Exact original group provider: " + str(g))
        archive_row = outer[f"originals/group{g}/artifact.zip"]
        need(archive_row["bytes"] == provider["artifact"]["bytes"] and archive_row["sha256"] == provider["artifact"]["sha256"], "Original nested archive digest: " + str(g))
        inner_prefix = provider["receipt"]["member"][:-len("summary.json")]
        inventory, kept = verify_inventory(packet, group["inventory"], "group" + str(g), inner_prefix, inner=True)
        accounted |= kept
        need(len(kept) - 1 == group["retained_text_files"], "Exact original group retained text count")
        summary_raw = packet[f"authenticated-text/group{g}/summary.json"]
        need(fp(summary_raw) == group["summary"] == fields(provider["receipt"]), "Exact original accepted group receipt")
        summary = parse(summary_raw)
        need(summary["complete"] is True and summary[f"group{g}_closed"] is True
             and summary["strict_native_sequence_accepted"] is True and summary["stock_sequence_accepted"] is True,
             "Original complete group stock/native sequences")
        need(summary["runtime"] == provider["receipt_runtime"]
             and str(summary["github_run_id"]) == str(provider["artifact"]["run_id"])
             and summary["github_sha"] == provider["artifact"]["head_sha"], "Exact original group runtime and run cohort")
        if g == 0:
            stock = summary["stock"]["root"]
            need(stock["accepted"] is True and stock["verdict"]["ok"] is True
                 and stock["verdict"]["verdict"] == "accepted"
                 and stock["command"]["completed"] is True and stock["command"]["exit_code"] == 0
                 and set(stock["ancestor_modules"]) == set(original["canonical"]), "Original accepted Group0 canonical stock cohort")
            for name, identity in original["canonical"].items():
                need(summary["native_canonical_inputs"][name]["source"] == stock["modules"][name]["source"] == identity
                     and summary["native_canonical_inputs"][name]["objects"] == stock["modules"][name]["objects"],
                     "One exact original stock/native canonical seed: " + name)
        for export in provider["exports"]:
            module = export["module"]
            section, key = export["record_pointer"]
            record = summary[section][key]
            objects = {n: fields(v) for n, v in export["objects"].items()}
            need(fields(inventory[export["source"]["member"]]) == fields(export["source"])
                 and record["source"] == fields(export["source"]) == fields(graph[module])
                 and record["objects"] == objects, "Original source and complete export family: " + module)
            check_family(inventory, inner_prefix + "native/build/" + module.replace(".", "/"), objects)
            value = {"source": export["source"], "objects": objects, "group": g, "fresh_replay": False}
            if module in chosen:
                need(fields(chosen[module]["source"]) == fields(value["source"]) and chosen[module]["objects"] == objects
                     and import_records[module] == record.get("imports", {}), "All duplicate original families/imports agree")
            else:
                chosen[module] = value
                import_records[module] = record.get("imports", {})
    need(len(chosen) == 69 and chosen == native["reused_modules"], "Exact original 69-module reused closure")
    for module, imports in import_records.items():
        for dep, binding in imports.items():
            need(binding["objects"] == chosen[dep]["objects"], "Exact original direct-import full family: " + module + " -> " + dep)
    modules = [q["module"] for q in original["quadrants"]] + [original["assembly"]["module"], original["audit"]["module"]]
    need(len(graph) == 75 and set(graph) == set(chosen) | set(modules) and len(native["commands"]) == 12, "Exact 75/69/6 closure and 12 commands")
    native_members = set()
    prefix = "native-result/native/build/"
    for module in graph:
        base = prefix + module.replace(".", "/")
        raw = packet["authenticated-text/outer/" + base + ".lean"]
        need(fp(raw) == fields(graph[module]) and re.findall(r"^import ([^\s]+)\s*$", raw.decode(), re.M) == graph[module]["imports"],
             "Exact selected source and imports: " + module)
        record = chosen[module] if module in chosen else native["new_modules"][module]
        native_members |= check_family(outer, base, record["objects"]) | {base + ".lean"}
    need({n for n, r in outer.items() if n.startswith(prefix) and not r["directory"]} == native_members,
         "Complete native tree has exactly the 75 source/object families")
    lean_bin = "/home/runner/work/_temp/root-standard-runtime/lean-4.33.1-linux/bin/"
    for i, module in enumerate(modules):
        for j, phase in enumerate(("compiler", "kernel")):
            record = native["commands"][2 * i + j]
            label = module + "-" + phase
            expected = ([lean_bin + "lean", *FLAGS, "-o", module.replace(".", "/") + ".olean", module.replace(".", "/") + ".lean"]
                        if phase == "compiler" else [lean_bin + "leanchecker", "-v", module])
            raw_prefix = "authenticated-text/outer/native-result/raw/" + label
            need(record["label"] == label and record["argv"] == expected and record["executed_argv"] == ["timeout", "--kill-after=30s", "1800s", *expected]
                 and record["exit_code"] == 0 and parse(packet[raw_prefix + ".json"]) == record, "Exact original strict native command: " + label)
            for stream in ("stdout", "stderr"):
                need(fp(packet[raw_prefix + "." + stream]) == fields(record[stream]), "Original native raw stream: " + label + "/" + stream)
            need(packet[raw_prefix + ".stderr"] == b"", "Clean native stderr: " + label)
            if phase == "kernel":
                need(packet[raw_prefix + ".stdout"].decode().strip() == "replaying " + module, "Exact genuine replay marker: " + module)
    setup_raw = packet["authenticated-text/outer/runtime-setup/receipt.json"]
    setup = parse(setup_raw)
    need(len(setup["commands"]) == 25 and fp(setup_raw) == native["runtime_setup"]["receipt"]
         and setup["commands"] == native["runtime_setup"]["commands"] and setup["runtime"] == native["runtime"] == original["runtime"],
         "Same exact 25-command pinned runtime receipt")
    for record in setup["commands"]:
        need(record["completed"] is True and record["exit_code"] == 0, "Original successful runtime command: " + record["label"])
        for stream in ("stdout", "stderr"):
            raw = packet["authenticated-text/outer/runtime-setup/raw/" + record["label"] + "." + stream]
            need(fp(raw) == fields(record[stream]), "Actual runtime raw stream: " + record["label"] + "/" + stream)
    need(set(packet) == accounted, "Every small receipt member belongs to the reviewed complete evidence inventory")
    report.update(receipt_authenticated=True, completion_eligible=True,
        status="ELIGIBLE_FOR_OWNED_Q1_Q2_COMPLETION", hosted_full_original_archive_authenticated=True,
        owned_scopes=[{k: s[k] for k in ("claim", "theorem", "exact_type", "source", "original_author")} for s in template["scopes"]],
        original_native_result=fp(native_bytes), groups=GROUPS, native_modules=75, reused_modules=69,
        fresh_modules=6, strict_native_commands=12, literal_contracts=6, runtime_commands=25)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("packet", "metadata", "repository", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    for name in ("run-id", "job-id", "artifact-id", "attempt"):
        parser.add_argument("--" + name, required=True, type=int)
    parser.add_argument("--head", required=True)
    args = parser.parse_args()
    if args.output.exists():
        parser.error("Refusing to overwrite an existing consumer result")
    report = {"schema": "e107-owned-q1-q2-peer-receipt-consumer-v1", "session": "sess-20261214-0607-026b",
        "status": "REJECTED_OR_INCOMPLETE", "receipt_authenticated": False, "completion_eligible": False,
        "claims_released": False, "template_modified": False, "local_full_original_archive_read": False,
        "hosted_full_original_archive_authenticated": False, "new_lean_execution": False,
        "job_log_independently_authenticated": False,
        "remote_mutation": False, "upstream_acceptance_inferred": False,
        "consumer": fp(Path(__file__).read_bytes()), "adapter_sha256": ADAPTER_SHA,
        "original_template_sha256": TEMPLATE_SHA, "failure": None, "argv": sys.argv}
    try:
        code = consume(args, report)
    except Exception as error:
        code = 1
        report["failure"] = type(error).__name__ + ": " + str(error)
    report["checks"] = len(CHECKS)
    report["failed_checks"] = sum(not c["passed"] for c in CHECKS)
    report["checks_log"] = CHECKS
    report["exit_code"] = code
    with args.output.open("x", encoding="utf-8") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({k: report[k] for k in ("status", "completion_eligible", "receipt_authenticated", "checks", "failure", "exit_code")}, sort_keys=True))
    return code


if __name__ == "__main__":
    raise SystemExit(main())
