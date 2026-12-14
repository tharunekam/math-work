#!/usr/bin/env python3
"""Reconcile the two endpoint research gates; never an upstream stock verdict.

Session: sess-20261214-0559-qx4d. Inputs must be original GitHub API responses
and full job logs obtained by the caller. This program makes no network calls.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import math
import re
import tarfile
import zipfile

SESSION = "sess-20261214-0559-qx4d"
REPO = "tharunekam/math-work"
RUN = 49226307819
ATTEMPT = 1
ACTIVATION = "7c834556234896b3bf9144da82a187afb7f37d5a"
ORIGINAL = "799c7dd7f2886677f1eb020a5b80d16c00c88f06"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
CWD = "/home/runner/work/math-work/math-work/formal"
BIN = "/home/runner/.elan/toolchains/leanprover--lean4---v4.33.1/bin/"
AREA = "verification/erdos1052/session-qx4d/endpoints/gate"
OLD = "verification/erdos1052/session-a0bd/endpoints"
JOBS = {"UnitaryEndpointExclusions": 151439438199, "UnitaryNextSeedBounds": 151439438558}
TARGETS = list(JOBS)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUEST_SHA = "a3e55a5e3899a95c3d9171c2abedecb38ceedbe1d813f297c635f76bbd587125"
REQUEST_BLOB = "bcb6c5f7c0249feb4352cf0c3c8a675d88905e58"
AUDIT_SHA = "64c5677632c705ab078c8ed1d8e226b654613a8bd50c3a9e738b5e4fcd6ea22b"
AUDIT_BLOB = "d42f43505f749baf4b6fda39cdc56ba6b1a70007"
CONTROLS = [
    ("evidence", AREA + "/check.py", 18974,
     "c4afe528f671b373bdd6ce13635d366d6e5797b75016b04f6e5a1e8d2102e1f1", "349fef9ebd7807561ac31d792603cb8e75307f69"),
    ("evidence", AREA + "/request.json", 8474, REQUEST_SHA, REQUEST_BLOB),
    ("original", OLD + "/request.json", 11433,
     "57548c34698cbe6b87e2f628ea5e03e2a7de5ae014b07e0ef88ca133c36b5c22", "9fcdfefdba9bd877892af0b4428ef52fff0257f3"),
    ("original", OLD + "/type-audit.lean", 2984, AUDIT_SHA, AUDIT_BLOB),
]
PACKAGES = {
    "mathlib": MATHLIB, "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
}
STAMP = re.compile(rb"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z ")


class ReconciliationError(ValueError):
    pass


def need(condition, message):
    if not condition:
        raise ReconciliationError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def digest_stream(stream):
    size, digest = 0, hashlib.sha256()
    while chunk := stream.read(1024 * 1024):
        size += len(chunk)
        digest.update(chunk)
    return size, digest.hexdigest()


def strict_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def bad_constant(value):
        raise ReconciliationError("Nonfinite JSON constant: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=bad_constant)


def hex64(value):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) is not None


def indexed(items, key):
    result = {}
    for item in items:
        value = item[key]
        need(value not in result, "Duplicate " + key + ": " + str(value))
        result[value] = item
    return result


def read_request(raw):
    need(len(raw) == 8474 and sha(raw) == REQUEST_SHA and blob(raw) == REQUEST_BLOB,
         "Request differs from the reviewed activation")
    request = strict_json(raw)
    need(request["state"] == "READY" and request["session"] == SESSION, "Wrong request state/session")
    need(len(request["modules"]) == 22 and len(request["audits"]) == 8, "Wrong request cardinality")
    need(request["kernel_modules"] == TARGETS and request["kernel_timeout_seconds"] == 7200,
         "Wrong kernel configuration")
    return request


def parse_log(raw):
    """Remove only GitHub timestamps and log line endings, then verify payload hashes."""
    original_lines = raw.splitlines(keepends=True)
    stamped = [bool(STAMP.match(line)) for line in original_lines]
    lines = [STAMP.sub(b"", line, count=1).removesuffix(b"\r\n").removesuffix(b"\n")
             for line in original_lines]

    def one(value):
        found = [i for i, line in enumerate(lines) if line == value]
        need(len(found) == 1, "Missing or duplicate marker: " + value.decode())
        return found[0]

    headers = [i for i, line in enumerate(lines) if line.startswith(b"QX4D_TEXT_BINDINGS ")]
    need(len(headers) == 1, "Missing or duplicate text bindings")
    header = headers[0]
    rb, re_ = one(b"QX4D_RECEIPT_JSON_BEGIN"), one(b"QX4D_RECEIPT_JSON_END")
    need(header < rb < re_, "Misordered or truncated receipt markers")
    bindings = strict_json(lines[header][len(b"QX4D_TEXT_BINDINGS "):])
    critical = [header] + list(range(rb, re_ + 1))
    receipt_raw = b"\n".join(lines[rb + 1:re_]) + b"\n"
    if bindings.get("audit_stdout_bytes") is None:
        missing = one(b"QX4D_TYPE_AXIOM_STDOUT_MISSING")
        need(missing > re_ and bindings.get("audit_stdout_sha256") is None, "Malformed missing-audit record")
        need(not any(line in [b"QX4D_TYPE_AXIOM_STDOUT_BEGIN", b"QX4D_TYPE_AXIOM_STDOUT_END"] for line in lines),
             "Conflicting missing/present audit markers")
        critical.append(missing)
        audit_raw = None
    else:
        ab, ae = one(b"QX4D_TYPE_AXIOM_STDOUT_BEGIN"), one(b"QX4D_TYPE_AXIOM_STDOUT_END")
        need(re_ < ab < ae, "Misordered or truncated audit markers")
        critical += list(range(ab, ae + 1))
        audit_lines = lines[ab + 1:ae]
        audit_raw = b"\n".join(audit_lines) + (b"\n" if audit_lines else b"")
        # The driver adds one framing LF only when a nonempty stream lacks it.
        if audit_raw and bindings.get("audit_stdout_bytes") == len(audit_raw) - 1:
            audit_raw = audit_raw[:-1]
    need(all(stamped[i] for i in critical), "Payload lacks original GitHub timestamp framing")
    for prefix, payload in [("receipt", receipt_raw), ("audit_stdout", audit_raw)]:
        if payload is None:
            continue
        need(type(bindings.get(prefix + "_bytes")) is int and bindings[prefix + "_bytes"] == len(payload),
             prefix + " byte count mismatch")
        need(bindings.get(prefix + "_sha256") == sha(payload), prefix + " SHA256 mismatch")
    receipt = strict_json(receipt_raw)
    need(isinstance(receipt, dict), "Receipt must be a JSON object")
    need(receipt_raw == (json.dumps(receipt, indent=2) + "\n").encode(),
         "Receipt is not the exact driver JSON serialization")
    printed_commands, summaries = [], []
    for line in lines[:header]:
        if not line.startswith(b"{"):
            continue
        try:
            item = strict_json(line)
        except (ValueError, TypeError):
            continue
        if isinstance(item, dict) and {"label", "argv", "exit_code", "stdout_sha256"} <= set(item):
            printed_commands.append(item)
        if isinstance(item, dict) and {"status", "module", "commands", "objects", "complete_two_module_gate"} <= set(item):
            summaries.append(item)
    need(isinstance(receipt.get("commands"), list) and printed_commands == receipt["commands"],
         "Separately printed command records are missing, mixed, or inconsistent")
    need(summaries == [{"status": receipt.get("status"), "module": receipt.get("module"),
                       "commands": len(receipt["commands"]), "objects": len(receipt.get("objects", [])),
                       "complete_two_module_gate": False}],
         "Missing or inconsistent final driver summary")
    return {"receipt": receipt, "receipt_raw": receipt_raw, "audit_raw": audit_raw,
            "log_bytes": len(raw), "log_sha256": sha(raw), "text_bindings": bindings}


def validate_metadata(run, jobs_doc, artifacts_doc):
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT, "Wrong run or attempt")
    need(run["head_sha"] == ACTIVATION and run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052",
         "Wrong activation source")
    need(run["repository"]["full_name"] == REPO, "Wrong repository")
    need(run["path"] == ".github/workflows/e1052-endpoints-qx4d.yml" and run["event"] == "push",
         "Wrong workflow or trigger")
    need(run["status"] == "completed" and run["conclusion"] == "success",
         "Run is incomplete or failed: " + str(run.get("conclusion")))
    jobs = indexed(jobs_doc["jobs"], "name")
    need(len(jobs) == 2 and jobs_doc.get("total_count", 2) == 2, "Incomplete or unexpected job inventory")
    artifacts = indexed(artifacts_doc["artifacts"], "name")
    need(len(artifacts) == 2 and artifacts_doc.get("total_count", 2) == 2,
         "Incomplete or unexpected artifact inventory")
    result = {}
    for module, job_id in JOBS.items():
        job = jobs["verify (" + module + ")"]
        need(job["id"] == job_id and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT,
             module + ": wrong job identity")
        need(job["head_sha"] == ACTIVATION and job["status"] == "completed" and job["conclusion"] == "success",
             module + ": job incomplete, failed, or mixed-source")
        steps = indexed(job["steps"], "name")
        for step in ["Require a finalized source manifest", "Authenticate and install the original pinned runtime",
                     "Compile all sources, audit eight types, and run one fresh kernel gate",
                     "Preserve exact sources, new objects, and real command results"]:
            need(steps[step]["status"] == "completed" and steps[step]["conclusion"] == "success",
                 module + ": required step did not succeed: " + step)
        name = f"e1052-endpoints-qx4d-{module}-{RUN}-{ATTEMPT}"
        artifact = artifacts[name]
        need(type(artifact["id"]) is int and artifact["id"] > 0, "Invalid artifact ID")
        need(artifact["expired"] is False and type(artifact["size_in_bytes"]) is int and artifact["size_in_bytes"] > 0,
             "Missing or expired artifact")
        need(artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == ACTIVATION,
             "Artifact source mismatch")
        need(isinstance(artifact["digest"], str) and artifact["digest"].startswith("sha256:") and
             hex64(artifact["digest"][7:]), "Artifact has no exact SHA256 digest")
        result[module] = {"job": job, "artifact": artifact}
    need(len({x["artifact"]["id"] for x in result.values()}) == 2, "Artifact reused for both lanes")
    return result


def expected_commands(request, module):
    commands = [("lean-version", ["lake", "env", "lean", "--version"], False, 600),
                ("build-original-1052", ["lake", "build", request["formal_build_target"]], False, 600)]
    for entry in request["modules"]:
        relative = entry["module"].replace(".", "/")
        argv = ["lake", "env", "lean", "-j1", "-DElab.async=false", "--json"]
        if entry["strict"]:
            argv.append("-DwarningAsError=true")
        argv += ["-o", CWD + "/.lake/build/lib/lean/" + relative + ".olean", relative + ".lean"]
        commands.append(("compile-" + entry["module"], argv, entry["strict"], 600))
    commands += [
        ("fresh-type-and-axiom-audit", ["lake", "env", "lean", "-j1", "-DElab.async=false",
                                      "-DwarningAsError=true", "--json", "EndpointAuditA0bd.lean"], True, 600),
        ("kernel-" + module, ["lake", "env", BIN + "leanchecker", "--fresh", "-v", module], False, 7200),
    ]
    return commands


def validate_receipt(parsed, request, module):
    rec, audit_raw = parsed["receipt"], parsed["audit_raw"]
    need(isinstance(audit_raw, bytes) and audit_raw, "Required raw audit was not reached")
    fixed = {"schema": "e1052-endpoint-minimal-qx4d-lane-v1", "session": SESSION,
             "scope": "Original-predicate endpoint applications; not the registered parent",
             "module": module, "required_kernel_modules": TARGETS, "status": "passed", "success": True,
             "errors": [], "request_sha256": REQUEST_SHA, "request_git_blob": REQUEST_BLOB,
             "passed_kernel_modules": [module], "official_stock_verdict": None,
             "complete_two_module_gate": False, "old_native_objects_reused": False}
    for key, value in fixed.items():
        need(key in rec and rec[key] == value and type(rec[key]) is type(value), "Wrong receipt field: " + key)
    need(isinstance(rec["lean_version"], str) and "version 4.33.1," in rec["lean_version"] and LEAN in rec["lean_version"],
         "Wrong Lean version")
    before = rec["bindings_before"]
    need(before == rec["bindings_after"], "Input or binary identity changed")
    need(before["heads"] == {"evidence": ACTIVATION, "original": ORIGINAL,
         "canonical": request["canonical_commit"], "formal": FORMAL, "mathlib": MATHLIB}, "Wrong source heads")
    need(before["package_pins"] == PACKAGES, "Wrong package revisions")
    need(set(before["binaries"]) == {"lean", "leanchecker"}, "Missing compiler binary identity")
    for name, binary in before["binaries"].items():
        need(binary["path"] == BIN + name and hex64(binary["sha256"]), "Wrong binary identity: " + name)
    expected_files = list(CONTROLS)
    fs = request["formal_source"]
    expected_files += [
        ("formal", fs["path"], None, fs["sha256"], fs["git_blob"]),
        ("formal", "lake-manifest.json", 3152,
         "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9", "fae5d498d3f9dc3f6d1efd7c2adc03dd5bb6c8d6"),
        ("formal", "lean-toolchain", 25,
         "3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71", "a8afa7d1b02d96f0671eba854a8dc4b416beb473"),
    ]
    expected_files += [(e["repository"], e["path"], None, e["sha256"], e["git_blob"]) for e in request["modules"]]
    need(len(before["files"]) == len(expected_files) == 29, "Wrong input file inventory")
    files = {}
    for item, (repository, path, size, digest, git_blob) in zip(before["files"], expected_files, strict=True):
        need(set(item) == {"repository", "path", "bytes", "sha256", "git_blob"}, "Malformed file binding")
        need((item["repository"], item["path"], item["sha256"], item["git_blob"]) ==
             (repository, path, digest, git_blob), "Input source/control differs: " + path)
        need(type(item["bytes"]) is int and item["bytes"] > 0 and (size is None or item["bytes"] == size),
             "Wrong input byte count: " + path)
        key = repository + ":" + path
        need(key not in files, "Duplicate input binding")
        files[key] = item
    expected_sources = [{**entry, "bytes": files[entry["repository"] + ":" + entry["path"]]["bytes"]}
                        for entry in request["modules"]]
    need(rec["sources"] == expected_sources, "Actual source list differs from request/input bindings")
    expected_staged = [{"path": e["module"].replace(".", "/") + ".lean", "bytes": e["bytes"],
                        "sha256": e["sha256"], "git_blob": e["git_blob"]} for e in expected_sources]
    expected_staged += [{"path": "EndpointAuditA0bd.lean", "bytes": 2984, "sha256": AUDIT_SHA, "git_blob": AUDIT_BLOB}]
    need(rec["staged_sources_before"] == rec["staged_sources_after"] == expected_staged, "Staged sources changed")
    objects = indexed(rec["objects"], "path")
    expected_objects = {
        entry["module"].replace(".", "/") + ".olean" + suffix
        for index, entry in enumerate(request["modules"])
        for suffix in (["", ".server", ".private"] if index < 16 else [""])
    }
    need(set(objects) == expected_objects and len(objects) == 54, "Missing/extra native object parts")
    for item in objects.values():
        need(set(item) == {"path", "bytes", "sha256"} and type(item["bytes"]) is int and item["bytes"] > 0
             and hex64(item["sha256"]), "Malformed native object binding")
    archive = rec["object_archive"]
    need(archive["path"] == "native-objects.tar.gz" and type(archive["bytes"]) is int and archive["bytes"] > 0
         and hex64(archive["sha256"]), "Missing native archive binding")
    expected = expected_commands(request, module)
    need(len(rec["commands"]) == len(expected) == 26, "Wrong number of real commands")
    strict_by_label = {}
    for command, (label, argv, strict, timeout) in zip(rec["commands"], expected, strict=True):
        need(set(command) == {"label", "argv", "cwd", "exit_code", "elapsed_seconds", "stdout_sha256",
                             "stderr_sha256", "timeout_seconds", "timed_out"}, "Malformed command receipt")
        need(command["label"] == label and command["argv"] == argv and command["cwd"] == CWD,
             "Wrong command or execution directory: " + label)
        need(type(command["exit_code"]) is int and command["exit_code"] == 0 and command["timed_out"] is False,
             "Failed or timed-out command: " + label)
        need(command["timeout_seconds"] == timeout, "Changed command limit: " + label)
        elapsed = command["elapsed_seconds"]
        need(type(elapsed) in (int, float) and math.isfinite(elapsed) and elapsed >= 0, "Invalid elapsed time")
        need(hex64(command["stdout_sha256"]) and hex64(command["stderr_sha256"]), "Missing stream hashes")
        strict_by_label[label] = strict
    warnings = indexed(rec["inherited_diagnostics"], "label")
    for label, warning in warnings.items():
        need(label in strict_by_label and not strict_by_label[label] and warning["warnings"],
             "Warning violates the original strict policy")
        need(all(m.get("severity") == "warning" for m in warning["warnings"]), "Malformed inherited diagnostic")
    messages = [strict_json(line) for line in audit_raw.decode("utf-8").splitlines() if line.strip()]
    need(len(messages) == 16 and all(m.get("severity") == "information" for m in messages),
         "The literal type/axiom audit did not report exactly 16 information messages")
    for name, item in zip(request["audits"], messages[:8], strict=True):
        text = str(item.get("data", ""))
        need(name + " :" in text and "Erdos1052.IsUnitaryPerfect n" in text and "p ^ 2 ∣ n ↔ p = 53" in text,
             "Missing original predicate or unique-53 biconditional in audit")
    axioms = {}
    for item in messages[8:]:
        found = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", str(item.get("data", "")))
        need(found is not None, "Malformed axiom audit")
        name, values = found.groups()
        need(name not in axioms, "Duplicate axiom report")
        axioms[name] = sorted(x.strip() for x in values.split(",") if x.strip())
    need(set(axioms) == set(request["audits"]) and all(set(a) <= ALLOWED for a in axioms.values()),
         "Missing axiom report or unapproved axiom")
    need(rec["axioms"] == axioms, "Receipt and raw axiom reports disagree")
    audit_command = rec["commands"][24]
    need(audit_command["stdout_sha256"] == sha(audit_raw), "Audit command and embedded stdout disagree")
    return {"commands": 26, "sources": 22, "objects": 54,
            "inherited_warning_count": sum(len(w["warnings"]) for w in warnings.values()),
            "kernel_seconds": rec["commands"][-1]["elapsed_seconds"]}


def diagnostics(raw):
    result = []
    for line in raw.decode("utf-8", errors="replace").splitlines():
        try:
            item = strict_json(line)
        except (ValueError, TypeError):
            continue
        if isinstance(item, dict):
            result.append(item)
    return result


def verify_artifact(path, metadata, parsed, request, request_raw, module):
    """Authenticate every ZIP member and actual native object body without extracting files."""
    with path.open("rb") as stream:
        size, digest = digest_stream(stream)
    need(size == metadata["size_in_bytes"] and digest == metadata["digest"][7:], "ZIP/API identity mismatch")
    rec = parsed["receipt"]
    streams = {c["label"] + suffix for c in rec["commands"] for suffix in [".stdout", ".stderr"]}
    source_names = {"sources/" + e["module"].replace(".", "/") + ".lean" for e in request["modules"]}
    source_names.add("sources/EndpointAuditA0bd.lean")
    expected_names = streams | source_names | {
        "setup.log", "setup.exit", "lean-version.txt", "cache.log", "package-pins.tsv",
        "receipt.json", "request.json", "formal-1052.lean", "native-objects.tar.gz",
    }
    need(len(expected_names) == 84, "Internal artifact inventory mismatch")
    manifest, native_manifest = [], []
    with zipfile.ZipFile(path) as archive:
        infos = archive.infolist()
        need(len(infos) == 84 and len({i.filename for i in infos}) == 84, "Missing/extra/duplicate ZIP members")
        need({i.filename for i in infos} == expected_names, "ZIP paths do not match this verifier")
        for info in infos:
            name = PurePosixPath(info.filename)
            need(not info.is_dir() and not name.is_absolute() and ".." not in name.parts and "\\" not in info.filename,
                 "Unsafe ZIP member")
            with archive.open(info) as stream:
                member_size, member_hash = digest_stream(stream)
            need(member_size == info.file_size, "ZIP member length mismatch")
            manifest.append({"path": info.filename, "bytes": member_size, "sha256": member_hash})
        members = indexed(manifest, "path")
        need(archive.read("receipt.json") == parsed["receipt_raw"], "ZIP/log receipt mismatch")
        need(archive.read("fresh-type-and-axiom-audit.stdout") == parsed["audit_raw"], "ZIP/log audit mismatch")
        need(archive.read("request.json") == request_raw, "ZIP request mismatch")
        need(archive.read("setup.exit").strip() == b"0", "Runtime setup failed")
        need(archive.read("lean-version.txt").decode().strip() == rec["lean_version"], "Setup Lean version mismatch")
        need(archive.read("lean-version.stdout").decode().strip() == rec["lean_version"], "Recorded Lean version mismatch")
        package_lines = [line.split("\t") for line in archive.read("package-pins.tsv").decode().splitlines()]
        need(len(package_lines) == 9 and all(len(x) == 2 for x in package_lines) and dict(package_lines) == PACKAGES,
             "Actual package-pin file mismatch")
        formal = archive.read("formal-1052.lean")
        need(sha(formal) == request["formal_source"]["sha256"] and blob(formal) == request["formal_source"]["git_blob"],
             "Actual Formal1052 source mismatch")
        for entry in rec["sources"]:
            raw = archive.read("sources/" + entry["module"].replace(".", "/") + ".lean")
            need((len(raw), sha(raw), blob(raw)) == (entry["bytes"], entry["sha256"], entry["git_blob"]),
                 "Actual Lean source mismatch: " + entry["module"])
        audit = archive.read("sources/EndpointAuditA0bd.lean")
        need((len(audit), sha(audit), blob(audit)) == (2984, AUDIT_SHA, AUDIT_BLOB), "Literal audit source mismatch")
        need(len(re.findall(rb"^#check \(", audit, re.M)) == 8, "Wrong literal type count")
        need(re.findall(rb"^#print axioms (\S+)", audit, re.M) == [x.encode() for x in request["audits"]],
             "Wrong literal axiom list")
        observed_warnings = []
        for command, (_, _, strict, _) in zip(rec["commands"], expected_commands(request, module), strict=True):
            label = command["label"]
            out, err = archive.read(label + ".stdout"), archive.read(label + ".stderr")
            need(sha(out) == command["stdout_sha256"] and sha(err) == command["stderr_sha256"],
                 "Actual command stream hash mismatch: " + label)
            observed = diagnostics(out) + diagnostics(err)
            need(not any(x.get("severity") == "error" for x in observed), "Actual error diagnostic")
            warning = [x for x in observed if x.get("severity") == "warning"]
            need(not strict or not warning, "Actual strict-policy warning")
            if warning:
                observed_warnings.append({"label": label, "warnings": warning})
        need(observed_warnings == rec["inherited_diagnostics"], "Actual inherited diagnostics mismatch")
        replay_ack = ("replaying " + module + " with --fresh").encode()
        need(replay_ack in archive.read("kernel-" + module + ".stdout").splitlines(), "No fresh-replay acknowledgement")
        native = rec["object_archive"]
        need(members["native-objects.tar.gz"] == native, "Compressed native archive hash/size mismatch")
        expected_objects = indexed(rec["objects"], "path")
        with archive.open("native-objects.tar.gz") as compressed:
            native_manifest = verify_native_archive(compressed, expected_objects)
    return {"zip_bytes": size, "zip_sha256": digest, "zip_member_count": 84,
            "command_streams_rehashed": 52, "native_objects_rehashed": 54,
            "native_object_bytes_rehashed": sum(x["bytes"] for x in native_manifest),
            "zip_members": manifest, "native_objects": native_manifest}


def verify_native_archive(compressed, expected_objects):
    seen, native_manifest = set(), []
    with tarfile.open(fileobj=compressed, mode="r|gz") as tar:
        for member in tar:
            name = PurePosixPath(member.name)
            need(member.isfile() and not name.is_absolute() and ".." not in name.parts and "\\" not in member.name,
                 "Unsafe/nonregular native archive member")
            need(member.name in expected_objects and member.name not in seen, "Missing/extra/duplicate native object")
            seen.add(member.name)
            stream = tar.extractfile(member)
            need(stream is not None, "Unreadable native object")
            with stream:
                body_size, body_hash = digest_stream(stream)
            expected = expected_objects[member.name]
            need(body_size == member.size == expected["bytes"] and body_hash == expected["sha256"],
                 "Actual native object body mismatch: " + member.name)
            native_manifest.append({"path": member.name, "bytes": body_size, "sha256": body_hash})
    need(seen == set(expected_objects) and len(seen) == 54, "Incomplete native archive")
    return native_manifest


def validate_pair(parsed_lanes):
    need(set(parsed_lanes) == set(TARGETS), "Two distinct successful module lanes are required")
    left, right = [parsed_lanes[module]["receipt"] for module in TARGETS]
    for field in ["bindings_before", "bindings_after", "sources", "staged_sources_before",
                  "staged_sources_after", "objects", "axioms", "lean_version"]:
        need(left[field] == right[field], "Lane source/runtime/native-object mismatch: " + field)


def parse_mappings(values, required):
    result = {}
    for value in values:
        module, separator, name = value.partition("=")
        need(separator and module in TARGETS and module not in result and name, "Invalid/duplicate module=path input")
        result[module] = Path(name)
    need(not required or set(result) == set(TARGETS), "Both distinct job logs are required")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ["run-json", "jobs-json", "artifacts-json", "request-json", "output-dir"]:
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--job-log", action="append", default=[], metavar="MODULE=PATH")
    parser.add_argument("--artifact-zip", action="append", default=[], metavar="MODULE=PATH")
    args = parser.parse_args()
    output = args.output_dir.resolve()
    output.mkdir(parents=True, exist_ok=True)
    report = {
        "schema": "e1052-endpoint-qx4d-reconciliation-v1", "session": SESSION,
        "run_id": RUN, "run_attempt": ATTEMPT, "activation_commit": ACTIVATION,
        "scope": "Two endpoint research kernel gates; not the registered parent",
        "success": False, "status": "INCOMPLETE_OR_FAILED", "errors": [],
        "official_stock_verdict": None, "upstream_submission_or_merge_claimed": False,
        "input_hashes": {}, "lanes": {}, "metadata_origin": "Caller-supplied original GitHub API responses",
        "metadata_origin_independently_authenticated_by_this_program": False,
        "zip_or_native_bytes_authenticated_without_supplied_zip": False,
        "same_source_two_lane_invariants": False, "full_artifact_authentication": False,
    }
    parsed_lanes = {}
    observed_run_status = None
    try:
        logs = parse_mappings(args.job_log, True)
        zips = parse_mappings(args.artifact_zip, False)
        raw = {}
        for key in ["run_json", "jobs_json", "artifacts_json", "request_json"]:
            data = getattr(args, key).read_bytes()
            raw[key] = data
            report["input_hashes"][key] = {"bytes": len(data), "sha256": sha(data)}
        request = read_request(raw["request_json"])
        run, jobs, artifacts = (strict_json(raw[key]) for key in ["run_json", "jobs_json", "artifacts_json"])
        observed_run_status = run.get("status")
        report["observed_run"] = {"status": observed_run_status, "conclusion": run.get("conclusion")}
        metadata = None
        try:
            metadata = validate_metadata(run, jobs, artifacts)
        except Exception as error:
            report["errors"].append({"stage": "metadata", "type": type(error).__name__, "message": str(error)})
        for module in TARGETS:
            lane = {"job_id": JOBS[module], "success": False, "artifact_bytes_verified": False}
            report["lanes"][module] = lane
            try:
                log_raw = logs[module].read_bytes()
                lane.update({"raw_log_bytes": len(log_raw), "raw_log_sha256": sha(log_raw)})
                parsed = parse_log(log_raw)
                (output / (module + ".receipt.json")).write_bytes(parsed["receipt_raw"])
                if parsed["audit_raw"] is not None:
                    (output / (module + ".type-axiom.stdout")).write_bytes(parsed["audit_raw"])
                lane["text_bindings"] = parsed["text_bindings"]
                lane["reported_receipt_status"] = parsed["receipt"].get("status")
                lane["reported_receipt_errors"] = parsed["receipt"].get("errors")
                lane["validation"] = validate_receipt(parsed, request, module)
                if metadata is not None:
                    lane["artifact"] = {k: metadata[module]["artifact"][k]
                                        for k in ["id", "name", "size_in_bytes", "digest", "expired"]}
                    if module in zips:
                        verified = verify_artifact(zips[module], metadata[module]["artifact"], parsed, request, raw["request_json"], module)
                        verification_raw = (json.dumps(verified, indent=2) + "\n").encode()
                        (output / (module + ".artifact-verification.json")).write_bytes(verification_raw)
                        lane["artifact_verification_sha256"] = sha(verification_raw)
                        lane["artifact_verification"] = {k: v for k, v in verified.items() if k not in ["zip_members", "native_objects"]}
                        lane["artifact_bytes_verified"] = True
                parsed_lanes[module] = parsed
                lane["success"] = metadata is not None
            except Exception as error:
                lane["error"] = {"type": type(error).__name__, "message": str(error)}
                report["errors"].append({"stage": module, **lane["error"]})
        if len(parsed_lanes) == 2:
            validate_pair(parsed_lanes)
            report["same_source_two_lane_invariants"] = True
        report["success"] = not report["errors"] and len(parsed_lanes) == 2
        if report["success"]:
            count = sum(lane["artifact_bytes_verified"] for lane in report["lanes"].values())
            report["status"] = ["PASSED_LOG_RECONCILIATION", "PASSED_MIXED_RECONCILIATION", "PASSED_FULL_RECONCILIATION"][count]
            report["full_artifact_authentication"] = count == 2
    except Exception as error:
        report["errors"].append({"stage": "inputs_or_cross_lane", "type": type(error).__name__, "message": str(error)})
    if not report["success"]:
        report["status"] = "INCOMPLETE" if observed_run_status in ["queued", "in_progress", "waiting", "pending"] else "FAILED_RECONCILIATION"
    report_raw = (json.dumps(report, indent=2) + "\n").encode()
    (output / "reconciliation.json").write_bytes(report_raw)
    print(json.dumps({"status": report["status"], "success": report["success"],
                      "report_sha256": sha(report_raw), "errors": report["errors"]}))
    return 0 if report["success"] else (2 if report["status"] == "INCOMPLETE" else 1)


if __name__ == "__main__":
    raise SystemExit(main())
