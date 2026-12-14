#!/usr/bin/env python3
"""Authenticate one completed donor gate and export existing evidence bytes.

Session: sess-20261214-0559-qx4d. No Lean execution or proof reconstruction.
"""
from pathlib import Path, PurePosixPath
from datetime import datetime
import argparse
import base64
import hashlib
import io
import json
import math
import os
import posixpath
import re
import sys
import tarfile
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

SESSION = "sess-20261214-0559-qx4d"
REPO = "tharunekam/math-work"
ROOT = "/home/runner/work/math-work/math-work"
FORMAL = ROOT + "/formal"
STAGE = ROOT + "/stage-donor-three-second-qx4d"
RELEASE = "/home/runner/work/_temp/lean-4.33.1-linux"
AREA = "verification/erdos1052/session-qx4d/donor-three-second/gate"
PREFIX = "donor-three-second-qx4d/"
TARGETS = ["DonorThreeSecondCoreQx4d", "DonorThreeFirst7759",
           "DonorThreeSecondApplicationQx4d", "TypeAuditQx4d"]
REPOS = {"evidence": ROOT + "/evidence", "prior": ROOT + "/prior-source",
         "core": ROOT + "/core-source", "application": ROOT + "/application-source",
         "canonical": ROOT + "/checker", "formal": FORMAL}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PACKAGES = {
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
}
STAMP = re.compile(rb"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z ")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(raw):
    return {"bytes": len(raw), "sha256": sha(raw)}


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def strict_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def nonfinite(value):
        raise ValueError("Nonfinite JSON: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=nonfinite)


def safe_name(name):
    p = PurePosixPath(name)
    need(name and not p.is_absolute() and ".." not in p.parts and "\\" not in name,
         "Unsafe archive/output path")


def hash_stream(stream):
    size, digest = 0, hashlib.sha256()
    while chunk := stream.read(1024 * 1024):
        size += len(chunk)
        digest.update(chunk)
    return {"bytes": size, "sha256": digest.hexdigest()}


def exact_identity(raw, expected, label):
    need(identity(raw) == {k: expected[k] for k in ("bytes", "sha256")}, label + ": byte identity differs")
    if "git_blob" in expected:
        need(blob(raw) == expected["git_blob"], label + ": Git blob differs")


def parse_log(raw):
    original = raw.splitlines(keepends=True)
    stamped = [bool(STAMP.match(line)) for line in original]
    lines = [STAMP.sub(b"", line, count=1).removesuffix(b"\r\n").removesuffix(b"\n") for line in original]
    def one(marker):
        positions = [i for i, line in enumerate(lines) if line == marker]
        need(len(positions) == 1, "Missing or duplicate log marker: " + marker.decode())
        return positions[0]
    bindings_lines = [i for i, line in enumerate(lines) if line.startswith(b"QX4D_DONOR_TEXT_BINDINGS ")]
    need(len(bindings_lines) == 1, "Missing or duplicate donor text bindings")
    index = bindings_lines[0]
    bindings = strict_json(lines[index][len(b"QX4D_DONOR_TEXT_BINDINGS "):])
    critical = [index]
    def block(name, expected):
        begin, end = one(b"QX4D_DONOR_" + name + b"_BEGIN"), one(b"QX4D_DONOR_" + name + b"_END")
        need(index < begin < end, "Truncated or misordered log payload")
        critical.extend(range(begin, end + 1))
        payload_lines = lines[begin + 1:end]
        body = b"\n".join(payload_lines) + (b"\n" if payload_lines else b"")
        if body and expected["bytes"] == len(body) - 1:
            body = body[:-1]
        exact_identity(body, expected, name.decode())
        return body
    receipt_raw = block(b"RECEIPT_JSON", bindings["receipt"])
    receipt = strict_json(receipt_raw)
    need(receipt_raw == (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode(),
         "Receipt serialization differs from exact driver output")
    streams = {}
    for label in ["TYPE_AUDIT", "NAMED_AXIOMS"]:
        expected = bindings["streams"][label]
        if expected is None:
            missing = one(("QX4D_DONOR_" + label + "_MISSING").encode())
            critical.append(missing)
            need(missing > index, "Misordered missing audit")
            streams[label] = None
        else:
            streams[label] = block(label.encode(), expected)
    need(all(stamped[i] for i in critical), "Payload lacks original GitHub timestamp framing")
    commands = []
    for line in lines[:index]:
        if line.startswith(b"{"):
            try:
                item = strict_json(line)
            except (ValueError, TypeError):
                continue
            if isinstance(item, dict) and {"label", "argv", "exit_code", "stdout_identity"} <= set(item):
                commands.append(item)
    need(commands == receipt["commands"], "Separately printed commands are missing, mixed or truncated")
    return {"receipt": receipt, "receipt_raw": receipt_raw, "streams": streams,
            "log_identity": identity(raw), "text_bindings": bindings}


def tracked_inputs(request, pins):
    tracked = request["controls"] + request["modules"] + [request["type_audit"]]
    tracked += [
        {"repository": "evidence", "path": AREA + "/verify.py", **pins["driver"]},
        {"repository": "evidence", "path": AREA + "/request.json", **pins["request"]},
        {"repository": "evidence", "path": AREA + "/prepared-workflow.yml", **pins["workflow"]},
        {"repository": "evidence", "path": request["active_workflow_path"], **pins["workflow"]},
        {"repository": "formal", "path": "lean-toolchain"},
    ]
    tracked += [{"repository": "canonical", "path": e["path"], "git_blob": e["blob"]}
                for e in request["canonical_source_blobs"]]
    need(len(tracked) == 17, "Wrong bound source/control inventory")
    return tracked


def expected_commands(request, pins, package_names):
    lean, lake, kernel = [RELEASE + "/bin/" + name for name in ["lean", "lake", "leanchecker"]]
    expected = []
    def add(label, argv, cwd, env=None, timeout=60, meaningful=False):
        expected.append({"label": label, "argv": argv, "cwd": cwd, "env": env,
                         "limit": timeout, "meaningful": meaningful})
    def snapshot(phase):
        for name, repo in REPOS.items():
            add(phase + "-head-" + name, ["git", "rev-parse", "HEAD"], repo)
            add(phase + "-diff-" + name, ["git", "diff", "--name-only", "HEAD"], repo)
        for name in package_names:
            repo = FORMAL + "/.lake/packages/" + name
            add(phase + "-package-" + name, ["git", "rev-parse", "HEAD"], repo)
            add(phase + "-package-diff-" + name, ["git", "diff", "--name-only", "HEAD"], repo)
        for i, source in enumerate(tracked_inputs(request, pins)):
            add(f"{phase}-blob-{i}", ["git", "rev-parse", "HEAD:" + source["path"]],
                REPOS[source["repository"]])
    def compile_and_kernel(name):
        add("compile-" + name, [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true",
            "--json", "-o", name + ".olean", name + ".lean"], STAGE, "target", 7200, True)
        add("kernel-" + name, [kernel, "-v", name], STAGE, "target", 7200, True)
    add("lean-version", [lean, "--version"], FORMAL, meaningful=True)
    snapshot("before")
    add("lean-path", [lake, "env", "printenv", "LEAN_PATH"], FORMAL, "build", meaningful=True)
    compile_and_kernel(TARGETS[0])
    for i, module in enumerate(request["canonical_modules"], 1):
        add("stage-canonical-" + str(i), [lean, "--run", REPOS["canonical"] + "/tools/oma_stage.lean",
            REPOS["canonical"], module, "--git"], FORMAL, "build", 7200, True)
    add("build-canonical", [lake, "build", *request["canonical_modules"]], FORMAL, "build", 7200, True)
    for module in TARGETS[1:]:
        compile_and_kernel(module)
    add("named-axioms", [lean, "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json",
        "NamedAxiomsQx4d.lean"], STAGE, "target", 7200, True)
    snapshot("after")
    need(len(expected) == 108 and sum(x["meaningful"] for x in expected) == 14,
         "Wrong complete command protocol")
    return expected


def axiom_messages(raw, names):
    rows = [strict_json(line) for line in raw.decode().splitlines() if line.strip()]
    need(len(rows) == len(names), "Wrong axiom report count")
    found = {}
    for row, name in zip(rows, names, strict=True):
        need(row["severity"] == "information", "Non-information axiom report")
        match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                             row.get("data", ""), re.S)
        need(match is not None and match[1] == name and name not in found, "Wrong or duplicate named axiom report")
        values = [x.strip() for x in match[2].split(",") if x.strip()] if match[2] else []
        need(len(values) == len(set(values)) and set(values) <= ALLOWED, "Nonstandard or duplicate axiom")
        found[name] = values
    return found



def input_source_body(archive, source, external_workflow, active_workflow_path):
    """Read a real ZIP member, with one explicitly disclosed hidden-file fallback."""
    member = PREFIX + "input-sources/" + source["repository"] + "/" + source["path"]
    provenance = {"repository": source["repository"], "path": source["path"],
                  "origin": "original artifact ZIP", "zip_member": member}
    if member in archive.namelist():
        return archive.read(member), provenance
    need(source["repository"] == "evidence" and source["path"] == active_workflow_path ==
         ".github/workflows/e1052-donor-three-second-qx4d.yml",
         "Missing mandatory archived input source: " + member)
    template = PREFIX + "input-sources/evidence/" + AREA + "/prepared-workflow.yml"
    need(archive.read(template) == external_workflow,
         "External pinned active workflow differs from archived prepared workflow")
    return external_workflow, {
        "repository": source["repository"], "path": source["path"],
        "origin": "external pinned activation Git workflow",
        "zip_member": None, "omitted_zip_member": member, "external_input": "workflow.yml",
        "byte_identical_archived_template": template,
    }

def verify(inputs, pins, output):
    for filename, key in [("request.json", "request"), ("verify.py", "driver"), ("workflow.yml", "workflow")]:
        exact_identity(inputs[filename], pins[key], filename)
    request = strict_json(inputs["request.json"])
    driver = inputs["verify.py"].decode()
    frozen = re.findall(r"EXPECTED = json.loads\(r'''(.*?)'''\)", driver, re.S)
    need(len(frozen) == 1, "Missing exact frozen driver request")
    frozen = strict_json(frozen[0])
    need(request == {**frozen, "driver_sha256": pins["driver"]["sha256"],
                     "prepared_workflow_sha256": pins["workflow"]["sha256"]}, "Driver/request pins differ")
    need(request["state"] == "READY" and request["session"] == SESSION and
         request["kernel_modules"] == TARGETS and request["kernel_mode"] == "each_target_module_over_genuine_imports",
         "Wrong donor proof scope")
    need(request["lean_toolchain"] == "leanprover/lean4:v4.33.1" and
         request["mathlib_commit"] == PACKAGES["mathlib"] and
         request["lean_commit"] == "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" and
         request["repository_commits"]["formal"] == "9097e2f90e66d2f6244209cb1c07f7120d17ec53" and
         request["lean_archive_sha256"] == "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235" and
         [request[k] for k in ["compile_timeout_seconds", "kernel_timeout_seconds", "canonical_timeout_seconds",
                              "total_timeout_seconds"]] == [7200, 7200, 7200, 14400], "Changed runtime or limits")
    run, job, artifacts = [strict_json(inputs[n]) for n in ["run.json", "job.json", "artifacts.json"]]
    need(run["id"] == pins["run_id"] and run["run_attempt"] == pins["run_attempt"] and
         run["head_sha"] == pins["activation"] and run["repository"]["full_name"] == REPO and
         run["path"] == request["active_workflow_path"] and run["event"] == "push" and
         run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052", "Wrong source run identity")
    need(job["id"] == pins["job_id"] and job["run_id"] == pins["run_id"] and
         job["run_attempt"] == pins["run_attempt"] and job["head_sha"] == pins["activation"] and
         job["name"] == "verify", "Wrong source job identity")
    matches = [a for a in artifacts["artifacts"] if a["id"] == pins["artifact"]["id"]]
    need(len(matches) == 1 and artifacts["total_count"] == len(artifacts["artifacts"]) == 1,
         "Missing or ambiguous artifact inventory")
    artifact = matches[0]
    need(artifact["name"] == f'donor-three-second-qx4d-{pins["activation"]}-{pins["run_attempt"]}' and
         artifact["size_in_bytes"] == pins["artifact"]["bytes"] and
         artifact["digest"] == "sha256:" + pins["artifact"]["sha256"] and artifact["expired"] is False and
         artifact["workflow_run"]["id"] == pins["run_id"] and
         artifact["workflow_run"]["head_sha"] == pins["activation"], "Artifact source/digest mismatch")
    exact_identity(inputs["artifact.zip"], pins["artifact"], "actual artifact ZIP")
    parsed = parse_log(inputs["job.log"])
    rec = parsed["receipt"]
    (output / "receipt.json").write_bytes(parsed["receipt_raw"])
    for label, raw in parsed["streams"].items():
        if raw is not None:
            (output / (label + ".stdout")).write_bytes(raw)
    need(run["status"] == job["status"] == "completed" and
         run["conclusion"] == job["conclusion"] == "success", "Original gate run/job did not succeed")
    for name in ["Install exact official Lean and pinned Mathlib cache",
                 "Compile standalone core then verify the exact donor slice",
                 "Preserve actual sources, native objects, streams and receipts"]:
        steps = [s for s in job["steps"] if s["name"] == name]
        need(len(steps) == 1 and steps[0]["status"] == "completed" and steps[0]["conclusion"] == "success",
             "Original required step failed or missing")
    fixed = {"schema": "e1052-donor-three-second-qx4d-receipt-v1", "session": SESSION,
             "status": "passed", "success": True, "errors": [], "stock_verdict": None,
             "scope": "Exact q=3,j=2 support slice; no full donor or root completion",
             "kernel_mode": "each_target_module_over_genuine_imports", "fresh_all_imports": False,
             "fresh_target_objects": True, "passed_kernel_modules": TARGETS}
    for key, value in fixed.items():
        need(type(rec.get(key)) is type(value) and rec[key] == value, "Wrong gate receipt field: " + key)
    need(rec["request"] == identity(inputs["request.json"]) and rec["driver"] == identity(inputs["verify.py"]),
         "Receipt/control byte identity mismatch")
    before = rec["bindings_before"]
    need(before == rec["bindings_after"], "Source/runtime/package identities changed")
    need(before["heads"] == {"evidence": pins["activation"], **request["repository_commits"]} and
         before["packages"] == PACKAGES, "Wrong source heads or package pins")
    need(before["tracked_changes"] == {k: "lakefile.toml" if k == "formal" else "" for k in REPOS},
         "Unexpected tracked repository changes")
    need(set(before["runtime"]) >= {"lean", "lake", "leanchecker"}, "Missing runtime identities")
    for name, entry in before["runtime"].items():
        expected_path = RELEASE + ("/lib/lean/" + name.split(":", 1)[1] if name.startswith("shared-library:") else "/bin/" + name)
        need(entry["path"] == expected_path and type(entry["bytes"]) is int and entry["bytes"] > 0 and
             re.fullmatch("[0-9a-f]{64}", entry["sha256"]), "Malformed official runtime binding")
    need(rec["installation"] == {"archive_url": request["lean_archive_url"],
         "archive_sha256": request["lean_archive_sha256"], "archive_verified": True, "release_root": RELEASE},
         "Official runtime installation receipt differs")
    need("version 4.33.1," in rec["lean_version"] and request["lean_commit"] in rec["lean_version"],
         "Wrong actual Lean version")
    native = rec["objects"]
    need(native and native == rec["all_native_objects_after"], "Native object inventory changed")
    for module in TARGETS:
        need("stage/" + module + ".olean" in native, "Missing target object")
    for module in request["canonical_modules"]:
        need("formal/.lake/build/lib/lean/" + module.replace(".", "/") + ".olean" in native,
             "Missing genuine canonical object")
    need(rec["native_archive"]["members"] == len(native) and
         rec["native_archive"]["includes_partial_failure_outputs"] is False, "Partial/missing native archive")
    archive_manifest, input_manifest, canonical_manifest, native_manifest = {}, [], {}, {}
    input_provenance, omitted_input_members = [], []
    exports = {}
    with zipfile.ZipFile(io.BytesIO(inputs["artifact.zip"])) as archive:
        infos = archive.infolist()
        need(len(infos) == len({i.filename for i in infos}), "Duplicate ZIP member")
        for info in infos:
            safe_name(info.filename)
            need(not info.is_dir(), "Unexpected ZIP directory")
            with archive.open(info) as stream:
                archive_manifest[info.filename] = hash_stream(stream)
            need(archive_manifest[info.filename]["bytes"] == info.file_size, "ZIP length mismatch")
        def read(name):
            return archive.read(PREFIX + name)
        need(read("receipt.json") == parsed["receipt_raw"] and read("request.json") == inputs["request.json"] and
             read("verify.py") == inputs["verify.py"], "ZIP/log/control bytes differ")
        need(strict_json(read("lean-installation.json")) == rec["installation"] ==
             strict_json(archive.read("lean-installation.json")), "Archived runtime receipt differs")
        need(archive.read("lean-version.txt").decode().strip() == rec["lean_version"],
             "Archived setup Lean version differs")
        tracked = tracked_inputs(request, pins)
        need(len(before["files"]) == 17, "Wrong bound file inventory")
        for source, actual in zip(tracked, before["files"], strict=True):
            raw, provenance = input_source_body(archive, source, inputs["workflow.yml"],
                                                request["active_workflow_path"])
            input_provenance.append(provenance)
            if provenance["zip_member"] is None:
                omitted_input_members.append(provenance["omitted_zip_member"])
            need(actual["repository"] == source["repository"] and actual["path"] == source["path"],
                 "Bound source order/path differs")
            exact_identity(raw, actual, source["path"])
            for key in ("bytes", "sha256", "git_blob"):
                need(key not in source or actual[key] == source[key], "Pinned source differs: " + source["path"])
            input_manifest.append(actual)
        manifest = strict_json(read("input-sources/formal/lake-manifest.json"))
        need({p["name"]: p["rev"] for p in manifest["packages"]} == PACKAGES and len(manifest["packages"]) == 9,
             "Actual dependency manifest differs")
        need(read("input-sources/formal/lean-toolchain") == b"leanprover/lean4:v4.33.1\n", "Toolchain bytes differ")
        original_lakefile = read("lakefile.original.toml")
        exact_identity(original_lakefile, request["formal_original_lakefile"], "original lakefile")
        suffix = "".join('\n[[lean_lib]]\nname = "' + name + '"\nglobs = ["' + name + '.+"]\n'
                         'leanOptions = { autoImplicit = true, relaxedAutoImplicit = true }\n'
                         for name in ["OMAStatements", "OMAReductions"]).encode()
        staged_lakefile = original_lakefile + suffix
        need(read("lakefile.staged.toml") == staged_lakefile and
             before["staged_lakefile"] == identity(staged_lakefile), "Canonical staging configuration differs")
        staged = {module["module"] + ".lean": {k: module[k] for k in ("bytes", "sha256")}
                  for module in request["modules"] + [request["type_audit"]]}
        all_names = [name for module in request["modules"] for name in module["theorems"]]
        need(len(all_names) == len(set(all_names)) == 8, "Wrong eight theorem names")
        named_source = ("".join("import " + module["module"] + "\n" for module in request["modules"]) +
                        "\n/-!\n# Named donor theorem axiom audit\n\nSession sess-20261214-0559-qx4d.\nThis file requests the exact eight named declarations in the frozen source manifest.\n-/\n\n" + "".join("#print axioms " + name + "\n" for name in all_names)).encode()
        need(identity(named_source) == {"bytes": 737, "sha256":
             "e78b5b449332ddc2d84efb5e27e7eff9cfd8e35ef090eb62f5169b163f279697"},
             "Final generated named-audit bytes differ")
        staged["NamedAxiomsQx4d.lean"] = identity(named_source)
        need(rec["staged_sources_before"] == rec["staged_sources_after"] == staged, "Staged source identities differ")
        for name, ident in staged.items():
            exact_identity(read(name), ident, name)
        need(read("NamedAxiomsQx4d.lean") == named_source, "Named audit source differs")
        canonical_manifest = rec["canonical_sources_before_build"]
        need(canonical_manifest and canonical_manifest == rec["canonical_sources_after"], "Canonical staged sources changed")
        for name, ident in canonical_manifest.items():
            need(name.startswith(("OMAStatements/", "OMAReductions/")) and name.endswith(".lean"), "Wrong staged source path")
            exact_identity(read("canonical-sources/" + name), ident, name)
        raw_path = read("lean-path.stdout").decode().strip()
        paths = [posixpath.normpath(posixpath.join(FORMAL, p)) for p in raw_path.split(":") if p]
        expected_paths = {FORMAL + "/.lake/packages/" + n + "/.lake/build/lib/lean" for n in PACKAGES}
        expected_paths |= {FORMAL + "/.lake/build/lib/lean", RELEASE + "/lib/lean"}
        need("\n" not in raw_path and len(paths) == len(expected_paths) and set(paths) == expected_paths and
             rec["LEAN_PATH"] == ":".join([STAGE, *paths]), "Unexpected import search path")
        expected = expected_commands(request, pins, [p["name"] for p in manifest["packages"]])
        need(len(rec["commands"]) == len(expected), "Incomplete command sequence")
        for command, spec in zip(rec["commands"], expected, strict=True):
            label = spec["label"]
            need(command["label"] == label and command["argv"] == spec["argv"] and command["cwd"] == spec["cwd"],
                 "Wrong real command: " + label)
            need(type(command["exit_code"]) is int and command["exit_code"] == 0 and command["timed_out"] is False and
                 "exception" not in command and "process_group_cleanup" not in command, "Failed/interrupted command: " + label)
            need(type(command["timeout_seconds"]) is int and 1 <= command["timeout_seconds"] <= spec["limit"] and
                 type(command["elapsed_seconds"]) in (int, float) and math.isfinite(command["elapsed_seconds"]) and
                 command["elapsed_seconds"] >= 0, "Wrong command resource record")
            need(datetime.fromisoformat(command["started_utc"]) <= datetime.fromisoformat(command["finished_utc"]),
                 "Command timestamps reversed")
            if spec["env"] is None:
                need("LEAN_PATH" not in command, "Unexpected environment override")
            else:
                need("LEAN_PATH" in command and command["LEAN_PATH"] == (rec["LEAN_PATH"] if spec["env"] == "target" else None),
                     "Wrong command import environment")
            for side in ["stdout", "stderr"]:
                name = label + "." + side
                need(command[side] == name, "Command stream path differs")
                raw = read(name)
                exact_identity(raw, command[side + "_identity"], name)
                if spec["meaningful"]:
                    exports["commands/" + name] = raw
            if command["argv"][0] == "git":
                arguments = command["argv"][1:]
                if arguments == ["rev-parse", "HEAD"]:
                    names = [name for name, path in REPOS.items() if path == command["cwd"]]
                    wanted = before["heads"][names[0]] if names else PACKAGES[command["cwd"].split("/")[-1]]
                elif arguments == ["diff", "--name-only", "HEAD"]:
                    wanted = "lakefile.toml" if command["cwd"] == FORMAL else ""
                else:
                    index = int(label.rsplit("-", 1)[1])
                    wanted = before["files"][index]["git_blob"]
                need(read(label + ".stdout").decode().strip() == wanted, "Actual Git identity stream differs")
            if label.startswith("compile-") or label == "named-axioms":
                need(not read(label + ".stderr").strip(), "Strict compiler stderr is nonempty")
                rows = [strict_json(line) for line in read(label + ".stdout").decode().splitlines() if line.strip()]
                need(all(row["severity"] == "information" for row in rows), "Strict compiler diagnostic rejected")
        need(read("lean-version.stdout").decode().strip() == rec["lean_version"], "Actual Lean version output differs")
        audit_raw, named_raw = read("compile-TypeAuditQx4d.stdout"), read("named-axioms.stdout")
        need(audit_raw == parsed["streams"]["TYPE_AUDIT"] and named_raw == parsed["streams"]["NAMED_AXIOMS"],
             "Raw audit log/ZIP mismatch")
        audit_rows = [strict_json(line) for line in audit_raw.decode().splitlines() if line.strip()]
        signature = "DonorThreeSecondApplicationQx4d.registered_slice"
        need(len(audit_rows) == 2 and all(row["severity"] == "information" for row in audit_rows) and
             signature + " :" in audit_rows[0]["data"], "Literal signature audit failed")
        single_axiom_raw = (json.dumps(audit_rows[1]) + "\n").encode()
        need(axiom_messages(single_axiom_raw, [signature]) == rec["literal_type_axioms"] and
             axiom_messages(named_raw, all_names) == rec["axioms"], "Original axiom reports differ")
        archive_record = rec["native_archive"]
        need(archive_record["path"] == "native-objects.tar.gz" and
             archive_manifest[PREFIX + archive_record["path"]] ==
             {k: archive_record[k] for k in ("bytes", "sha256")}, "Native archive compressed identity differs")
        with archive.open(PREFIX + "native-objects.tar.gz") as compressed:
            with tarfile.open(fileobj=compressed, mode="r|gz") as tar:
                for member in tar:
                    safe_name(member.name)
                    need(member.isfile() and member.name in native and member.name not in native_manifest,
                         "Extra/duplicate/nonregular native object")
                    body = tar.extractfile(member)
                    need(body is not None, "Unreadable native object")
                    with body:
                        actual = hash_stream(body)
                    need(actual == native[member.name] and actual["bytes"] == member.size, "Native body digest differs")
                    native_manifest[member.name] = actual
        need(native_manifest == native, "Missing native object bodies")
        expected_zip = {"cache.log", "lean-installation.json", "lean-version.txt"} | {
            PREFIX + name for name in ["receipt.json", "request.json", "verify.py", "lean-installation.json",
                                      "lakefile.original.toml", "lakefile.staged.toml", "native-objects.tar.gz"]}
        expected_zip |= {PREFIX + "input-sources/" + s["repository"] + "/" + s["path"] for s in tracked}
        expected_zip |= {PREFIX + name for name in staged}
        expected_zip |= {PREFIX + "canonical-sources/" + name for name in canonical_manifest}
        expected_zip |= {PREFIX + c["label"] + "." + side for c in rec["commands"] for side in ["stdout", "stderr"]}
        need(len(omitted_input_members) <= 1, "More than the one permitted hidden workflow omission")
        expected_zip.difference_update(omitted_input_members)
        need(set(archive_manifest) == expected_zip, "Missing or extra ZIP members")
    verification = {"schema": "e1052-donor-artifact-authentication-v1", "session": SESSION,
        "success": True, "source_run_id": pins["run_id"], "activation": pins["activation"],
        "artifact": pins["artifact"], "source_hashes": input_manifest,
        "input_source_provenance": input_provenance,
        "archived_input_source_count": len(input_manifest) - len(omitted_input_members),
        "omitted_input_members": omitted_input_members,
        "staged_source_hashes": staged, "canonical_source_hashes": canonical_manifest,
        "native_objects": native_manifest, "zip_members": archive_manifest,
        "commands_authenticated": 108, "command_streams_authenticated": 216,
        "exported_command_streams": 28, "kernel_modules": TARGETS,
        "kernel_mode": "each_target_module_over_genuine_imports", "fresh_all_imports": False,
        "lean_rerun": False, "native_binaries_exported": False, "stock_verdict": None,
        "runtime_binary_bodies_rehashed_by_collector": False,
        "runtime_evidence": "Official release archive pin and matching original before/after binary digests",
        "log_identity": parsed["log_identity"], "receipt_identity": identity(parsed["receipt_raw"])}
    verification_raw = (json.dumps(verification, indent=2, sort_keys=True) + "\n").encode()
    exports.update({"receipt.json": parsed["receipt_raw"], "artifact-verification.json": verification_raw,
                    "request.json": inputs["request.json"]})
    for name, raw in exports.items():
        destination = output / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
    return verification, exports


class SafeRedirects(urllib.request.HTTPRedirectHandler):
    def __init__(self):
        super().__init__()
        self.hosts = []

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        target = urllib.parse.urlsplit(newurl)
        host = target.hostname or ""
        need(target.scheme == "https" and target.username is None and target.password is None,
             "Unsafe download redirect")
        need(host == "api.github.com" or host.endswith(".blob.core.windows.net") or
             host.endswith(".githubusercontent.com") or host.endswith(".s3.amazonaws.com"),
             "Unexpected GitHub download host")
        self.hosts.append(host)
        forwarded = dict(req.headers) if host == "api.github.com" else {
            "User-Agent": "e1052-donor-final-collector", "Accept": "application/octet-stream"}
        return urllib.request.Request(newurl, headers=forwarded, method="GET")


def validate_pins(pins):
    need(pins["schema"] == "e1052-donor-final-collector-pins-v1" and pins["state"] == "READY" and
         pins["session"] == SESSION and pins["repository"] == REPO, "Final terminal pins are not READY")
    for name in ["run_id", "job_id", "run_attempt"]:
        need(type(pins[name]) is int and pins[name] > 0, "Missing run/job/attempt pin")
    need(re.fullmatch("[0-9a-f]{40}", pins["activation"] or ""), "Missing activation pin")
    need(type(pins["artifact"]["id"]) is int and pins["artifact"]["id"] > 0, "Missing artifact ID pin")
    for name in ["artifact", "request", "driver", "workflow"]:
        record = pins[name]
        need(type(record["bytes"]) is int and record["bytes"] > 0 and
             re.fullmatch("[0-9a-f]{64}", record["sha256"] or ""), "Unbound exact bytes: " + name)
        if name != "artifact":
            need(re.fullmatch("[0-9a-f]{40}", record["git_blob"] or ""), "Unbound source blob: " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", required=True, type=Path)
    parser.add_argument("--output-dir", required=True, type=Path)
    parser.add_argument("--input-dir", type=Path, help="Use original local API/log/source/ZIP files; no network calls")
    parser.add_argument("--no-log-export", action="store_true", help="Write exact export.json without printing its body")
    args = parser.parse_args()
    output = args.output_dir.resolve()
    need(not output.exists() or not any(output.iterdir()), "Use a new empty output directory")
    output.mkdir(parents=True, exist_ok=True)
    acquisition = output / "input-evidence"
    acquisition.mkdir()
    report = {"schema": "e1052-donor-final-collection-v1", "session": SESSION, "success": False,
              "errors": [], "lean_rerun": False, "stock_verdict": None, "retrievals": [],
              "input_hashes": {}, "metadata_origin": "caller-provided local files" if args.input_dir else
              "authenticated read-only GitHub GETs",
              "execution": {k: os.environ.get(k) for k in ["GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID",
                                                         "GITHUB_RUN_ATTEMPT"]}}
    try:
        pins_raw = args.pins.read_bytes()
        pins = strict_json(pins_raw)
        report["pins_identity"] = identity(pins_raw)
        (output / "pins.json").write_bytes(pins_raw)
        validate_pins(pins)
        filenames = ["run.json", "job.json", "artifacts.json", "job.log", "artifact.zip",
                     "request.json", "verify.py", "workflow.yml"]
        inputs = {}
        if args.input_dir:
            for filename in filenames:
                inputs[filename] = (args.input_dir / filename).read_bytes()
        else:
            token = os.environ.get("GITHUB_TOKEN", "")
            need(token and os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong repository or missing read token")
            redirects = SafeRedirects()
            opener = urllib.request.build_opener(redirects)
            def get(relative):
                url = "https://api.github.com/repos/" + REPO + "/" + relative
                for attempt in range(1, 5):
                    redirects.hosts = []
                    row = {"url": url, "attempt": attempt}
                    report["retrievals"].append(row)
                    delay = min(2 ** attempt, 16)
                    try:
                        request = urllib.request.Request(url, method="GET", headers={
                            "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
                            "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e1052-donor-final-collector"})
                        with opener.open(request, timeout=60) as response:
                            need(response.status == 200, "Unexpected HTTP response")
                            raw = response.read()
                            row["status"] = response.status
                            row["headers"] = {k: response.headers[k] for k in
                                ["Date", "ETag", "X-GitHub-Request-Id", "Content-Type", "Content-Length"]
                                if k in response.headers}
                        row.update(identity(raw))
                        row["redirect_hosts"] = list(redirects.hosts)
                        return raw
                    except urllib.error.HTTPError as error:
                        row["status"] = error.code
                        retry = error.code in {408, 429, 500, 502, 503, 504} or (
                            error.code == 403 and error.headers.get("X-RateLimit-Remaining") == "0")
                        wait, reset = error.headers.get("Retry-After"), error.headers.get("X-RateLimit-Reset")
                        try:
                            if wait is not None:
                                delay = max(delay, float(wait))
                            elif error.code == 403 and reset is not None:
                                delay = max(delay, float(reset) - time.time() + 1)
                        except ValueError:
                            retry = False
                        row["retry_delay_seconds"] = delay
                        error.close()
                        need(retry and attempt < 4 and 0 <= delay <= 60, "GET failed: HTTP " + str(error.code))
                    except (urllib.error.URLError, TimeoutError, ConnectionError) as error:
                        row["error"] = type(error).__name__
                        need(attempt < 4, "GET transport retries exhausted")
                    row["redirect_hosts"] = list(redirects.hosts)
                    time.sleep(delay)
                raise ValueError("GET retry exhaustion")
            routes = {
                "run.json": f'actions/runs/{pins["run_id"]}',
                "job.json": f'actions/jobs/{pins["job_id"]}',
                "artifacts.json": f'actions/runs/{pins["run_id"]}/artifacts?per_page=100',
                "job.log": f'actions/jobs/{pins["job_id"]}/logs',
                "artifact.zip": f'actions/artifacts/{pins["artifact"]["id"]}/zip',
            }
            for filename, route in routes.items():
                inputs[filename] = get(route)
                (acquisition / filename).write_bytes(inputs[filename])
            for filename, path in [("request.json", AREA + "/request.json"), ("verify.py", AREA + "/verify.py"),
                                   ("workflow.yml", ".github/workflows/e1052-donor-three-second-qx4d.yml")]:
                raw = get("contents/" + path + "?ref=" + pins["activation"])
                (acquisition / (filename + ".api.json")).write_bytes(raw)
                response = strict_json(raw)
                need(response["encoding"] == "base64", "Unexpected source encoding")
                inputs[filename] = base64.b64decode(response["content"])
        for filename, raw in inputs.items():
            report["input_hashes"][filename] = identity(raw)
            if filename != "artifact.zip" or not args.input_dir:
                (acquisition / filename).write_bytes(raw)
        verification, exports = verify(inputs, pins, output)
        files = []
        for name, raw in exports.items():
            encoded = base64.b64encode(raw).decode("ascii")
            files.append({"path": name, **identity(raw), "encoding": "base64",
                          "chunks": [encoded[i:i + 16384] for i in range(0, len(encoded), 16384)] or [""]})
        payload = {"schema": "e1052-donor-final-byte-export-v1", "session": SESSION,
                   "source_run_id": pins["run_id"], "source_job_id": pins["job_id"],
                   "activation": pins["activation"], "artifact": pins["artifact"],
                   "success": True, "lean_rerun": False, "stock_verdict": None,
                   "native_binaries_exported": False, "files": files}
        export_raw = (json.dumps(payload, indent=2) + "\n").encode()
        (output / "export.json").write_bytes(export_raw)
        report.update({"success": True, "verification_identity": identity(exports["artifact-verification.json"]),
                       "export_identity": identity(export_raw), "export_file_count": len(files),
                       "authenticated_command_streams": 216, "exported_command_streams": 28,
                       "native_objects_rehashed": len(verification["native_objects"])})
        print("QX4D_DONOR_EXPORT_BINDING " + json.dumps({**identity(export_raw), "file_count": len(files)}), flush=True)
        if not args.no_log_export:
            print("QX4D_DONOR_EXPORT_JSON_BEGIN", flush=True)
            sys.stdout.buffer.write(export_raw)
            sys.stdout.buffer.flush()
            print("QX4D_DONOR_EXPORT_JSON_END", flush=True)
    except Exception as error:
        report["errors"].append({"type": type(error).__name__,
            "message": str(error) if isinstance(error, (ValueError, KeyError)) else type(error).__name__})
    finally:
        raw = (json.dumps(report, indent=2) + "\n").encode()
        (output / "collection.json").write_bytes(raw)
        print("QX4D_DONOR_COLLECTION_BINDING " + json.dumps(identity(raw)), flush=True)
        print("QX4D_DONOR_COLLECTION_JSON_BEGIN", flush=True)
        sys.stdout.buffer.write(raw)
        sys.stdout.buffer.flush()
        print("QX4D_DONOR_COLLECTION_JSON_END", flush=True)
    return 0 if report["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
