#!/usr/bin/env python3
"""Authenticate the original E128 D2 final receipt, without running Lean.

Proof authorship remains with session46fb and the original source authors;
941d's provenance/capacity review is preserved. Session026b adds this data-only
closeout. Original Python validators are imported only from independently
pinned Git controls, never from extracted receipt files. No object body is
downloaded, reconstructed, loaded or independently rehashed by this reader.
"""
import argparse
import binascii
from datetime import datetime, timezone
import hashlib
import importlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import traceback
import zipfile

sys.dont_write_bytecode = True
SESSION = "sess-20261214-0607-026b"
PREFIX = "verification/erdos128/session-46fb"
CONTROL = PREFIX + "/shards/full-d2"
RUN, ATTEMPT, WORKFLOW = 49250059132, 1, 453243960
ACTIVATION = "557df7a130380f9fa441082580f8239fcf2c6bf9"
SOURCE = "f51b76cd5094565d00a3b5bfe40149cb6cbe7d4c"
TREE = "f92fd0bb21e6f80529a1d83eb52ae81f64b833d5"
WORKFLOW_PATH = ".github/workflows/erdos128-d2-full-session-46fb.yml"
BRANCH = "swarm/problem-Erdos128.erdos_128"
IDENTITY = {"run_id": str(RUN), "run_attempt": str(ATTEMPT),
            "control_commit": ACTIVATION, "workspace": "/home/runner/work/math-work/math-work"}
PLAN_BINDING = {"bytes": 155601, "sha256": "ba1646ba52be9932e228d96f3fbf904af268d1d9c1cb90b33037f8cb4a9d38d4",
                "git_blob": "4d1334cabcf5a0a03205007ad3201ff4691a59c1"}
BUNDLES_BINDING = {"bytes": 45455, "sha256": "b1034ccbf2466137631ea1c4acaed8597551f25dcf1551c033a034966c28270b",
                   "git_blob": "65c1622a6310a44e911fb488bc871982daabd6e3"}
SHARD_READER_BINDING = {"bytes": 9539, "sha256": "fcb55466f692ab453399a4f57ca08eddbd7c86385f9818d12d8d77f6e61bb571",
                        "git_blob": "0c0701aee264452fd47730e7698c1b79136daef2"}
FINAL_ARTIFACT_ID = 16738407374
FINAL_ARCHIVE_BINDING = {"bytes": 33865440, "sha256": "6335a4020a490f364bd71f1db0a2b1354d14c4d915c5ec1b53c4c09c6028d970",
                         "git_blob": "ae6a8e599fd7480e73316407ce5cd82542ee8c3d"}
FINAL_OBJECT_ARTIFACT_ID = 16737829343
FINAL_OBJECT_BYTES = 827443
FINAL_OBJECT_SHA256 = "230f4f8467ac54c7933413d5de4687b42228d07299a569cb52313b75df0b88e5"
CONTRACT_BINDING = {"bytes": 2539, "sha256": "9a3c149348948035b8b45e4872e83688bc7260e3f54c2e1ca882df76f6c07653",
                    "git_blob": "b0828a828041c0c08440c763d2a9080a3002a65f"}
ASSEMBLY_REQUEST_BINDING = {"bytes": 697075, "sha256": "400f7b28d126f3c7cdae919eaa06b7e5dca5a94399c00d9ac0a8c43d403418da",
                            "git_blob": "fa62003119be8a3051e4ddd7a283dd753575b24f"}
ROLES = [f"s{i:02d}" for i in range(24)]
ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
HEX64 = re.compile(r"[a-f0-9]{64}")
HEX40 = re.compile(r"[a-f0-9]{40}")
BIND_KEYS = ("bytes", "sha256", "git_blob")
MAX_MEMBERS, MAX_MEMBER_BYTES, MAX_EXPANDED_BYTES = 20000, 256000000, 512000000


class Audit:
    def __init__(self):
        self.checks = []
        self.stage = "initialization"
        self.observed = {}

    def require(self, condition, message):
        self.checks.append({"stage": self.stage, "check": message, "passed": bool(condition)})
        if not condition:
            raise ValueError(message)


def utc():
    return datetime.now(timezone.utc).isoformat()


def byte_binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def bound(row):
    return {k: row[k] for k in BIND_KEYS}


def safe_relative(name):
    if not isinstance(name, str) or not name or any(c in name for c in ("\\", ":", "\0", "\r", "\n")):
        raise ValueError("Invalid relative evidence path")
    parts = name.split("/")
    if name.startswith("/") or any(p in ("", ".", "..") for p in parts):
        raise ValueError("Noncanonical relative evidence path")
    return PurePosixPath(name)


def regular_file(path):
    path = Path(path).absolute()
    for p in (path, *path.parents):
        if p.is_symlink():
            raise ValueError("Symlink in input path: " + str(p))
    if not stat.S_ISREG(path.stat().st_mode):
        raise ValueError("Input is not a regular file: " + str(path))
    return path


def file_at(root, name):
    root = Path(root).absolute()
    path = regular_file(root.joinpath(*safe_relative(name).parts))
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError("Evidence file escapes root")
    return path


def file_binding(path):
    path = regular_file(path)
    size = path.stat().st_size
    sha, git = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    actual = 0
    with path.open("rb") as source:
        for block in iter(lambda: source.read(1024 * 1024), b""):
            actual += len(block)
            sha.update(block)
            git.update(block)
    if actual != size or path.stat().st_size != size:
        raise ValueError("Input changed while hashing")
    return {"bytes": actual, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def json_file(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError("Duplicate JSON key: " + key)
            result[key] = value
        return result
    return json.loads(regular_file(path).read_bytes(), object_pairs_hook=unique)


def binding_shape(row):
    return (type(row.get("bytes")) is int and row["bytes"] >= 0 and
            isinstance(row.get("sha256"), str) and HEX64.fullmatch(row["sha256"]) is not None and
            isinstance(row.get("git_blob"), str) and HEX40.fullmatch(row["git_blob"]) is not None)


def all_files(root):
    root = Path(root).absolute()
    if root.is_symlink() or not root.is_dir():
        raise ValueError("Evidence root must be a real directory")
    files, directories = [], []
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise ValueError("Symlink inside evidence")
        name = path.relative_to(root).as_posix()
        safe_relative(name)
        if path.is_file():
            regular_file(path)
            files.append(name)
        elif path.is_dir():
            directories.append(name)
        else:
            raise ValueError("Special file inside evidence")
    return files, directories


def bind_metadata(metadata, audit):
    audit.stage = "actual GitHub run/job/artifact metadata"
    audit.require(set(metadata) == {"run", "jobs", "artifacts", "artifact"}, "Exact metadata schema")
    run, jobs, artifacts = metadata["run"], metadata["jobs"], metadata["artifacts"]
    audit.require(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["workflow_id"] == WORKFLOW,
                  "Original run/attempt/workflow")
    audit.require(run["head_sha"] == ACTIVATION and run["head_branch"] == BRANCH and
                  run["path"].split("@")[0] == WORKFLOW_PATH and run["event"] == "push", "Original activation/branch/workflow path")
    audit.require(run["repository"]["full_name"] == "tharunekam/math-work" and
                  run["status"] == "completed" and run["conclusion"] == "success", "Original repository and terminal success")
    audit.require(jobs["total_count"] == len(jobs["jobs"]) == 26, "Exactly26 original jobs")
    jmap = {x["name"]: x for x in jobs["jobs"]}
    audit.require(len(jmap) == 26 and set(jmap) == {"assembly", "archive"} | {f"shards ({s})" for s in ROLES},
                  "Unique original job names and complete roles")
    audit.require(len({j["id"] for j in jobs["jobs"]}) == 26, "Unique original job IDs")
    for name, job in jmap.items():
        audit.require(job["run_id"] == RUN and job["head_sha"] == ACTIVATION and
                      job["status"] == "completed" and job["conclusion"] == "success", "Successful original job: " + name)
    audit.require(jmap["assembly"]["id"] == 151545443928 and jmap["archive"]["id"] == 151556251296,
                  "Exact assembly and archiver jobs")
    audit.require(artifacts["total_count"] == len(artifacts["artifacts"]) == 50, "Exactly50 original artifacts")
    amap = {x["name"]: x for x in artifacts["artifacts"]}
    expected_names = {f"e12846fulld2-{kind}-{role}-{RUN}-{ATTEMPT}" for kind in ("receipt", "objects") for role in ROLES}
    expected_names |= {f"e12846fulld2-final-{kind}-{RUN}-{ATTEMPT}" for kind in ("receipt", "objects")}
    audit.require(len(amap) == 50 and set(amap) == expected_names and len({x["id"] for x in amap.values()}) == 50,
                  "Unique exact25receipt/25object identities")
    for name, artifact in amap.items():
        audit.require(artifact["expired"] is False and artifact["workflow_run"]["id"] == RUN and
                      artifact["workflow_run"]["head_sha"] == ACTIVATION and
                      0 < artifact["size_in_bytes"] < 100000000 and
                      re.fullmatch(r"sha256:[a-f0-9]{64}", artifact["digest"]) is not None,
                      "Actual same-run available artifact: " + name)
    final = amap[f"e12846fulld2-final-receipt-{RUN}-{ATTEMPT}"]
    audit.require(metadata["artifact"] == final and final["id"] == FINAL_ARTIFACT_ID and
                  final["size_in_bytes"] == FINAL_ARCHIVE_BINDING["bytes"] and
                  final["digest"] == "sha256:" + FINAL_ARCHIVE_BINDING["sha256"], "Exact selected final receipt artifact")
    obj = amap[f"e12846fulld2-final-objects-{RUN}-{ATTEMPT}"]
    audit.require(obj["id"] == FINAL_OBJECT_ARTIFACT_ID and obj["size_in_bytes"] == FINAL_OBJECT_BYTES and
                  obj["digest"] == "sha256:" + FINAL_OBJECT_SHA256, "Final object artifact metadata only")
    return amap, jmap


def import_tree_scope(adapter, harness, allowed_python_paths, audit):
    """Reject import shadow code before any original parser is imported."""
    allowed = {Path(p).absolute() for p in allowed_python_paths}
    for directory in (Path(adapter).absolute(), Path(harness).absolute()):
        audit.require({p.absolute() for p in directory.glob("*.py")} ==
                      {p for p in allowed if p.parent == directory},
                      "Exact top-level Python inventory before import: " + str(directory))
        for path in directory.rglob("*"):
            audit.require(not path.is_symlink(), "No import-root symlink: " + str(path))
            audit.require(path.name != "__pycache__", "No cached-code directory before import: " + str(path))
            if path.is_file() and path.suffix.lower() in {".py", ".pyc", ".pyo", ".so", ".pyd", ".dll"}:
                audit.require(path.absolute() in allowed, "No unpinned importable code: " + str(path))


def code_origin_scope(control_root, receipt_root, audit):
    """Pinned archived code is still evidence, never an executable source."""
    receipt = Path(receipt_root).resolve()
    for relative in (CONTROL, PREFIX + "/harness"):
        actual = (Path(control_root) / relative).resolve()
        audit.require(not actual.is_relative_to(receipt),
                      "Git parser code must be outside extracted receipt: " + relative)


def pinned_controls(control_root, plan_path, audit):
    audit.stage = "reviewed Git parser closure"
    audit.require(sys.flags.isolated == 1, "Reader invoked with Python isolated mode")
    root = Path(control_root).absolute()
    audit.require(not root.is_symlink() and root.is_dir(), "Separate Git control root exists")
    audit.require(file_binding(plan_path) == PLAN_BINDING, "Exact frozen plan bytes before import")
    plan = json_file(plan_path)
    rows = plan["harness_files"] + plan["adapter_files"]
    audit.require(len(rows) == 21 and len({r["path"] for r in rows}) == 21, "Complete21-file control closure")
    extra = [plan["source_materialization"][k] for k in ("request", "commit_payload")]
    observed = []
    for row in rows + extra:
        path = file_at(root, row["path"])
        actual = file_binding(path)
        audit.require(binding_shape(row) and actual == bound(row), "Pinned Git control: " + row["path"])
        observed.append({"path": row["path"], **actual})
    adapter, harness = root / CONTROL, root / PREFIX / "harness"
    audit.require(file_binding(adapter / "bundles.py") == BUNDLES_BINDING, "Independent original bundles.py pin")
    import_tree_scope(adapter, harness, [root / r["path"] for r in rows if r["path"].endswith(".py")], audit)
    for directory in (adapter, harness):
        audit.require(not (directory / "__pycache__").exists() and not list(directory.glob("*.pyc")) and
                      not list(directory.glob("*.pyo")), "No cached Python substitutes: " + str(directory))
    parser_names = ("bundles", "common", "schema", "contracts", "run")
    audit.require(not any(name in sys.modules for name in parser_names), "No preloaded parser modules")
    sys.path.insert(0, str(adapter))
    b = importlib.import_module("bundles")
    expected = {r["path"]: r for r in rows}
    loaded = []
    for name in parser_names:
        relative = CONTROL + "/bundles.py" if name == "bundles" else PREFIX + "/harness/" + name + ".py"
        path = Path(sys.modules[name].__file__).absolute()
        audit.require(path == root / relative and file_binding(path) == bound(expected[relative]),
                      "Actual loaded Python path and bytes: " + name)
        loaded.append({"module": name, "path": relative, **bound(expected[relative])})
    audit.require(Path(b.HERE) == adapter and Path(b.HARNESS) == harness, "Original parser roots unchanged")
    audit.require(b.validate_plan(plan) == plan, "Unchanged full original plan validator")
    audit.require(file_binding(plan_path) == PLAN_BINDING, "Frozen plan unchanged after import")
    return b, plan, observed, loaded


def zip_inventory(archive, receipt, audit):
    audit.stage = "complete original final ZIP and extracted bytes"
    audit.require(file_binding(archive) == FINAL_ARCHIVE_BINDING, "Full original final ZIP Git/SHA256/size pin")
    extracted_files, extracted_dirs = all_files(receipt)
    seen, files, explicit_dirs, expanded = set(), {}, set(), 0
    with zipfile.ZipFile(regular_file(archive)) as zf:
        infos = zf.infolist()
        audit.require(0 < len(infos) <= MAX_MEMBERS, "Bounded complete ZIP inventory")
        for info in infos:
            name = info.filename[:-1] if info.is_dir() else info.filename
            safe_relative(name)
            audit.require(name not in seen and not (info.flag_bits & 1), "Unique unencrypted ZIP path: " + name)
            seen.add(name)
            kind = stat.S_IFMT(info.external_attr >> 16)
            audit.require(kind in (0, stat.S_IFREG, stat.S_IFDIR), "No special ZIP member: " + name)
            if info.is_dir():
                audit.require(kind in (0, stat.S_IFDIR) and info.file_size == 0 and info.CRC == 0,
                              "Empty directory ZIP member and CRC: " + name)
                explicit_dirs.add(name)
                continue
            audit.require(kind in (0, stat.S_IFREG) and 0 <= info.file_size <= MAX_MEMBER_BYTES,
                          "Regular bounded ZIP member: " + name)
            expanded += info.file_size
            audit.require(expanded <= MAX_EXPANDED_BYTES, "Bounded total expanded ZIP bytes")
            sha = hashlib.sha256()
            git = hashlib.sha1(b"blob " + str(info.file_size).encode() + b"\0")
            count, crc = 0, 0
            with zf.open(info) as stream:
                for block in iter(lambda: stream.read(1024 * 1024), b""):
                    count += len(block)
                    audit.require(count <= info.file_size, "ZIP member length upper bound: " + name)
                    sha.update(block)
                    git.update(block)
                    crc = binascii.crc32(block, crc)
            actual = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
            audit.require(count == info.file_size and (crc & 0xffffffff) == info.CRC, "ZIP full length and CRC: " + name)
            audit.require(file_binding(file_at(receipt, name)) == actual, "Extracted file equals original ZIP bytes: " + name)
            files[name] = actual
        audit.require(sorted(files) == extracted_files, "Exact ZIP/extracted file inventory")
        expected_dirs = set(explicit_dirs)
        for name in files:
            expected_dirs.update(p.as_posix() for p in PurePosixPath(name).parents if p.as_posix() != ".")
        audit.require(set(extracted_dirs) == expected_dirs, "Exact ZIP/extracted directory inventory")
        audit.require(not (set(files) & expected_dirs), "No ZIP file/directory ancestry collision")
    return files, {"members": len(infos), "files": len(files), "directories": len(explicit_dirs),
                   "expanded_bytes": expanded, "all_members_crc_checked": True}


def current_artifact_matches(old, current):
    return (all(old[k] == current[k] for k in ("id", "name", "size_in_bytes", "digest")) and
            old["expired"] is False and old["workflow_run"]["id"] == RUN and
            old["workflow_run"]["head_sha"] == ACTIVATION)


def shard_report_and_union(root, receipt, plan, amap, b, audit):
    audit.stage = "24 unchanged-reader shard reports and original embedded manifests"
    union, shards, summaries = {}, [], []
    runtime_identity = None
    expected_parser_rows = {r["path"]: r for r in plan["harness_files"] + plan["adapter_files"]}
    for spec in plan["shards"]:
        role = spec["id"]
        report_path = file_at(root, role + "/receipt-authentication.json")
        report = json_file(report_path)
        bundle_path = file_at(receipt, "shard-manifests/" + role + ".json")
        bundle = json_file(bundle_path)
        artifact = amap[f"e12846fulld2-receipt-{role}-{RUN}-{ATTEMPT}"]
        audit.require(report["schema_version"] == 1 and report["status"] == "SHARD_GATES_PASSED_RECEIPT_AUTHENTICATED" and
                      report["shard_id"] == role and report["identity"] == IDENTITY, "Successful exact shard report: " + role)
        audit.require(report["local_auditor"] == SHARD_READER_BINDING and report["auditor_bundles"] == BUNDLES_BINDING,
                      "Unchanged original shard reader and parser: " + role)
        expected_loaded = []
        for name in ("bundles", "common", "schema", "contracts", "run"):
            path = CONTROL + "/bundles.py" if name == "bundles" else PREFIX + "/harness/" + name + ".py"
            expected_loaded.append({"module": name, "path": path, **bound(expected_parser_rows[path])})
        audit.require(report["actually_imported_parsers_match_frozen_plan"] == expected_loaded,
                      "Original actual-loaded parser closure: " + role)
        audit.require(report["artifact"] == artifact and report["original_zip"]["bytes"] == artifact["size_in_bytes"] and
                      "sha256:" + report["original_zip"]["sha256"] == artifact["digest"] and binding_shape(report["original_zip"]),
                      "Shard original ZIP/current API binding: " + role)
        audit.require(report["plan"] == PLAN_BINDING and report["bundle"] == file_binding(bundle_path), "Embedded original shard manifest: " + role)
        audit.require(report["leaf_ids"] == spec["leaf_ids"] and report["leaves"] == 53 and
                      report["strict_proof_authentication"]["strict_compile_kernel_pairs"] == 68 and
                      report["strict_proof_authentication"]["named_axiom_targets"] == 404,
                      "Exact shard coverage/counts: " + role)
        audit.require(report["object_body_reauthentication_performed_locally"] is False and
                      report["object_body_reauthentication_deferred_to_same_run_final_assembly"] is True and
                      report["original_D2_donor_proved"] is False and report["full_Erdos128_proved"] is False and
                      report["registered_stock_verdict"] is None, "Original shard scope/body boundary: " + role)
        audit.require(bundle["schema_version"] == 1 and bundle["kind"] == "E128_D2_FULL_CHECKED_OBJECT_BUNDLE" and
                      bundle["identity"] == IDENTITY and bundle["shard_id"] == role and bundle["plan"] == PLAN_BINDING and
                      bundle["leaf_ids"] == spec["leaf_ids"], "Exact embedded bundle identity: " + role)
        audit.require(bundle["reserved_guard_audit_objects_exported"] is False and bundle["whole_domain_binding"] is False and
                      bundle["full_D2_donor_proved"] is False and bundle["registered_stock_verdict"] is None,
                      "Embedded shard conditional scope: " + role)
        audit.require(report["strict_proof_authentication"] == bundle["authentication"] and
                      report["environment_authentication"] == bundle["environment_authentication"] and
                      report["source_materialization_authentication"] == bundle["source_materialization"],
                      "Raw shard proof/runtime/materialization reconciliation: " + role)
        checked = bundle["authentication"]
        audit.require(checked["source_commit"] == SOURCE and checked["source_tree"] == TREE and
                      checked["request"] == bound(spec["request"]) and checked["strict_compile_kernel_pairs"] == 68 and
                      checked["named_axiom_targets"] == 404, "Exact shard source and requested gate: " + role)
        current_runtime = checked["runtime_identity"]
        audit.require(runtime_identity is None or current_runtime == runtime_identity, "Same native runtime across shards: " + role)
        runtime_identity = current_runtime
        entries = bundle["receipt_files"]
        paths = [r["path"] for r in entries]
        audit.require(paths == sorted(set(paths)) and all(binding_shape(r) for r in entries), "Unique bounded shard receipt manifest: " + role)
        for path in paths:
            safe_relative(path)
        audit.require(report["receipt_files_rehashed"] == len(entries) and
                      report["extraction"]["members"] >= len(entries) + 2 and
                      0 <= report["extraction"]["expanded_bytes"] <= 256 * 1024 * 1024,
                      "Complete original shard receipt rehash: " + role)
        audit.require([r["module"] for r in bundle["objects"]] == spec["exports"] and
                      set(checked["objects"]) == set(spec["exports"]), "Exact conditional export list: " + role)
        for row in bundle["objects"]:
            name = row["module"]
            b.module_name(name, exported=True)
            audit.require(binding_shape(row) and bound(row) == checked["objects"][name], "Object metadata backed by strict/kernel receipt: " + name)
            audit.require(name not in union or union[name] == row, "Repeated common object agreement: " + name)
            union[name] = row
        shards.append({"shard_id": role, "bundle": file_binding(bundle_path), "leaf_ids": spec["leaf_ids"]})
        summaries.append({"shard_id": role, "report": file_binding(report_path), "artifact_id": artifact["id"],
                          "original_zip": report["original_zip"], "bundle": file_binding(bundle_path),
                          "strict_compile_kernel_pairs": 68, "named_axiom_targets": 404})
    audit.require(sorted(union) == plan["assembly"]["imported_modules"] and len(union) == 1286, "Exact1286-module same-run imported union")
    audit.require(sorted(i for s in shards for i in s["leaf_ids"]) == list(range(1272)), "Exact disjoint1272leaf coverage")
    return union, shards, summaries, runtime_identity


def member_map(rows, audit, label):
    mapping = {}
    for row in rows:
        name = row["path"]
        safe_relative(name)
        audit.require(name not in mapping and type(row["bytes"]) is int and row["bytes"] >= 0 and
                      isinstance(row["sha256"], str) and HEX64.fullmatch(row["sha256"]) is not None,
                      "Unique original downloaded member: " + label + ":" + name)
        mapping[name] = {"bytes": row["bytes"], "sha256": row["sha256"]}
    return mapping


def original_download_metadata(receipt, plan, amap, b, audit):
    audit.stage = "original48ZIP download inventories, metadata only for object bodies"
    ip = file_at(receipt, "proof/artifact-index.json")
    dp = file_at(receipt, "proof/download-report.json")
    index, download = json_file(ip), json_file(dp)
    audit.require(index["identity"] == download["identity"] == IDENTITY and index["repository"] == "tharunekam/math-work",
                  "Original same-run download identity")
    old_run = index["run"]
    audit.require(old_run["id"] == RUN and old_run["run_attempt"] == ATTEMPT and old_run["head_sha"] == ACTIVATION and
                  old_run["path"].split("@")[0] == WORKFLOW_PATH, "Original download run snapshot retained")
    keys = {part + "-" + role for part in ("receipt", "objects") for role in ROLES}
    by_name = {x["artifact_name"]: x for x in download["artifacts"]}
    audit.require(set(index["artifacts"]) == keys and len(by_name) == len(download["artifacts"]) == 48 and
                  download["original_zip_digests_matched"] is True and download["whole_domain_binding"] is False,
                  "Complete original48ZIP download scope")
    inventories = []
    for role in ROLES:
        bp = file_at(receipt, "shard-manifests/" + role + ".json")
        bundle = json_file(bp)
        bb = file_binding(bp)
        receipt_expected = {row["path"]: {"bytes": row["bytes"], "sha256": row["sha256"]} for row in bundle["receipt_files"]}
        audit.require("bundle.json" not in receipt_expected and "receipt-SHA256SUMS" not in receipt_expected, "No reserved shard index aliases: " + role)
        receipt_expected["bundle.json"] = {k: bb[k] for k in ("bytes", "sha256")}
        sums = "".join(receipt_expected[p]["sha256"] + "  " + p + "\n" for p in sorted(receipt_expected)).encode()
        sb = byte_binding(sums)
        receipt_expected["receipt-SHA256SUMS"] = {k: sb[k] for k in ("bytes", "sha256")}
        om = {"schema_version": 1, "shard_id": role, "identity": IDENTITY, "bundle": bb, "objects": bundle["objects"]}
        ob = byte_binding((json.dumps(om, indent=2, sort_keys=True) + "\n").encode())
        objects_expected = {"manifest.json": {k: ob[k] for k in ("bytes", "sha256")}}
        for row in bundle["objects"]:
            objects_expected["objects/" + b.module_path(row["module"])] = {k: row[k] for k in ("bytes", "sha256")}
        for part, expected in (("receipt", receipt_expected), ("objects", objects_expected)):
            key = part + "-" + role
            name = f"e12846fulld2-{key}-{RUN}-{ATTEMPT}"
            item, current = index["artifacts"][key], amap[name]
            audit.require(current_artifact_matches(item, current), "Original download index/current API: " + key)
            audit.require(name in by_name, "Original download report role: " + key)
            got = by_name[name]
            audit.require(got["artifact_id"] == current["id"] and got["zip_bytes"] == current["size_in_bytes"] and
                          "sha256:" + got["zip_sha256"] == current["digest"] and got["original_zip_digest_matched"] is True,
                          "Original downloaded ZIP digest metadata: " + key)
            mapping = member_map(got["members"], audit, key)
            audit.require(mapping == expected, "Complete original downloaded member inventory: " + key)
            inventories.append({"role": key, "artifact_id": current["id"], "members": len(mapping),
                                "original_zip_bytes": current["size_in_bytes"], "original_zip_sha256": got["zip_sha256"],
                                "new_object_body_rehash": False})
    original_auth = {"artifact_index": file_binding(ip), "download_report": file_binding(dp),
                     "same_run_artifacts": 48, "all_extracted_files_rehashed": True}
    return original_auth, inventories


def original_proof_index(receipt, zip_files, verdict, b, audit):
    audit.stage = "original produced SHA256SUMS and omitted object metadata"
    raw = file_at(receipt, "proof/original-produced-SHA256SUMS").read_bytes()
    lines = raw.decode("utf-8").splitlines()
    parsed = {}
    for line in lines:
        audit.require(len(line) > 66 and line[64:66] == "  " and HEX64.fullmatch(line[:64]) is not None,
                      "Original index line format")
        name = line[66:]
        safe_relative(name)
        audit.require(name not in parsed, "Unique original proof index path: " + name)
        parsed[name] = line[:64]
    audit.require(list(parsed) == sorted(parsed) and raw == "".join(parsed[p] + "  " + p + "\n" for p in sorted(parsed)).encode(),
                  "Original exact sorted SHA256SUMS bytes")
    retained = {p[len("proof/"):]: v["sha256"] for p, v in zip_files.items()
                if p.startswith("proof/") and p != "proof/original-produced-SHA256SUMS"}
    for path, digest in retained.items():
        audit.require(parsed.get(path) == digest, "Retained original proof file index: " + path)
    primary = {"objects/" + b.module_path(o["module"]): o["sha256"] for o in verdict["objects"]}
    for path, digest in primary.items():
        audit.require(path not in retained and parsed.get(path) == digest, "Omitted original primary object index metadata: " + path)
    omitted = {p: d for p, d in parsed.items() if p not in retained}
    allowed_families = {base + suffix for base in primary for suffix in ("", ".private", ".server")}
    audit.require(set(primary) <= set(omitted) <= allowed_families, "Only exact module object families omitted from original receipt")
    return [{"path": p, "sha256": omitted[p], "body_rehashed_by_this_reader": False} for p in sorted(omitted)]


def authenticate(args, audit):
    metadata = json_file(args.metadata)
    amap, jobs = bind_metadata(metadata, audit)
    audit.stage = "separate Git code and receipt evidence roots"
    code_origin_scope(args.control_root, args.receipt, audit)
    b, plan, controls, loaded = pinned_controls(args.control_root, args.plan, audit)
    zip_files, zip_summary = zip_inventory(args.archive, args.receipt, audit)
    audit.observed["archive"] = FINAL_ARCHIVE_BINDING
    audit.observed["zip_inventory"] = zip_summary
    receipt = Path(args.receipt).absolute()
    audit.stage = "final original authenticated receipt manifest"
    rp = file_at(receipt, "authenticated-receipt.json")
    packaged = json_file(rp)
    audit.require(packaged["schema_version"] == 1 and packaged["kind"] == "E128_ORIGINAL_D2_FULL_RECEIPT" and
                  packaged["status"] == "passed" and packaged["identity"] == IDENTITY and
                  packaged["plan"] == PLAN_BINDING and packaged["source_commit"] == SOURCE, "Original final receipt identity and plan")
    audit.require(packaged["original_d2_donor_verified"] is True and packaged["original_rows_1_4_verified"] is True and
                  packaged["full_Erdos128_proved"] is False and packaged["H2_stock_verdict"] is None and
                  packaged["registered_stock_verdict"] is None and packaged["large_imported_objects_copied"] is False,
                  "Original final receipt exact scope and omitted-body boundary")
    entries = packaged["files"]
    paths = [row["path"] for row in entries]
    audit.require(paths == sorted(set(paths)) and sorted(paths + ["authenticated-receipt.json"]) == sorted(zip_files),
                  "Complete final authenticated manifest covers every original ZIP file")
    for row in entries:
        safe_relative(row["path"])
        audit.require(binding_shape(row) and zip_files[row["path"]] == bound(row), "Original final receipt member binding: " + row["path"])
    for row in plan["harness_files"] + plan["adapter_files"]:
        audit.require(zip_files["control/" + row["path"]] == bound(row), "Archived control equals reviewed Git source: " + row["path"])
    request_path = file_at(receipt, "proof/request.json")
    request = json_file(request_path)
    audit.require(file_binding(request_path) == ASSEMBLY_REQUEST_BINDING == bound(plan["assembly"]["request"]),
                  "Exact original final request")
    audit.require(bound(request["contract"]) == CONTRACT_BINDING and
                  byte_binding(request["contract"]["content"].encode()) == CONTRACT_BINDING,
                  "Exact five original literal contract source bytes")
    audit.require((len(request["modules"]), len(request["data"])) == (1329, 7), "Exact1336 original source inputs")
    verdict = json_file(file_at(receipt, "proof/verdict.json"))
    audit.stage = "unchanged strict original final proof validator"
    checked = b.authenticate_proof(receipt / "proof", plan, plan["assembly"], IDENTITY, assembly=True)
    audit.require(checked == packaged["proof_authentication"] and checked["strict_compile_kernel_pairs"] == 44 and
                  checked["named_axiom_targets"] == 1314, "Exact44compiler/kernel pairs and1314 named reports")
    commands = json_file(file_at(receipt, "proof/commands.json"))
    audit.require(len(commands) == 1472, "Exact1472 raw final proof command records")
    audit.require(len(verdict["objects"]) == 1330 and len(checked["objects"]) == 1329,
                  "Complete original final object digest inventory")
    audit.require(checked["source_commit"] == SOURCE and checked["source_tree"] == TREE, "Original proof source identity")
    audit.require(file_binding(file_at(receipt, "proof/objects/E128Expected46fb.lean")) == CONTRACT_BINDING,
                  "Actual compiled original five-contract source")
    data_source = {x["path"]: x for x in verdict["sources"]}
    audit.require(json_file(file_at(receipt, "proof/" + data_source[request["spec_path"]]["snapshot"])) == request["spec"],
                  "Original source specification equals frozen request")
    contract_snapshot = file_at(receipt, "proof/" + data_source[request["spec"]["contract_path"]]["snapshot"])
    audit.require(file_binding(contract_snapshot) == CONTRACT_BINDING and contract_snapshot.read_bytes() == request["contract"]["content"].encode(),
                  "Original immutable contract data equals compiled guard")
    audit.stage = "unchanged original runtime and materialization validators"
    runtime = json_file(file_at(receipt, "proof/runtime.json"))
    environment = b.authenticate_environment(receipt / "environment", runtime)
    materialization = b.authenticate_materialization(receipt / "source-materialization", plan, IDENTITY)
    audit.require(environment == packaged["environment_authentication"], "Original runtime byte-stream authentication matches")
    audit.require(materialization == packaged["source_authentication"] == verdict["source_materialization"],
                  "Original materialization byte-stream authentication matches")
    audit.require(json_file(file_at(args.control_root, PREFIX + "/harness/pins.json"))["allowed_axioms"] == ALLOWED_AXIOMS,
                  "Only three original standard axioms allowed")
    union, shard_rows, shard_reports, runtime_key = shard_report_and_union(args.shard_reports, receipt, plan, amap, b, audit)
    audit.stage = "original final imported object metadata union"
    imports = verdict["imports"]
    audit.require(json_file(file_at(receipt, "proof/import-authentication.json")) == imports, "Original import record equals final verdict")
    audit.require(imports["identity"] == IDENTITY and imports["plan"] == PLAN_BINDING and imports["shards"] == shard_rows and
                  imports["runtime_identity"] == runtime_key == checked["runtime_identity"], "Original import cohort and runtime")
    audit.require(imports["objects"] == [union[n] for n in sorted(union)] and imports["leaf_ids"] == list(range(1272)),
                  "Exact final1286 object metadata union and1272leaves")
    audit.require(imports["whole_domain_binding"] is False and imports["full_D2_donor_proved"] is False and
                  imports["serialized_object_bytes_are_not_peak_memory_measurements"] is True, "Original conditional-import scope retained")
    expected_common_bytes = sum(union[n]["bytes"] for n in plan["common_modules"])
    expected_leaf_bytes = sum(union[n]["bytes"] for n in b.LEAF_MODULES)
    audit.require(imports["serialized_common_object_bytes"] == expected_common_bytes and
                  imports["serialized_leaf_object_bytes"] == expected_leaf_bytes and
                  imports["serialized_imported_object_bytes"] == expected_common_bytes + expected_leaf_bytes,
                  "Original serialized byte totals are metadata, not RSS")
    original_download, downloaded_inventories = original_download_metadata(receipt, plan, amap, b, audit)
    audit.require(original_download == verdict["download_authentication"] == packaged["download_authentication"],
                  "Original same-run object-body authentication record reconciled without rerunning it")
    omitted_index = original_proof_index(receipt, zip_files, verdict, b, audit)
    audit.stage = "final source/control stability and completion"
    for row in controls:
        audit.require(file_binding(file_at(args.control_root, row["path"])) == bound(row), "Reviewed control unchanged after parsing: " + row["path"])
    audit.require(file_binding(args.plan) == PLAN_BINDING and file_binding(args.archive) == FINAL_ARCHIVE_BINDING,
                  "Plan and complete original ZIP unchanged after parsing")
    audit.require(sum(x["strict_compile_kernel_pairs"] for x in shard_reports) + 44 == 1676 and
                  sum(x["named_axiom_targets"] for x in shard_reports) + 1314 == 11010,
                  "Whole original proof coverage totals1676pairs/11010reports")
    return {
        "status": "AUTHENTICATED_ORIGINAL_D2_DONOR_ROWS_RECEIPTS_NO_NEW_OBJECT_BODY_REHASH",
        "complete": True, "original_d2_donor_receipt_authenticated": True, "original_rows_1_4_receipt_authenticated": True,
        "original_run": {"id": RUN, "attempt": ATTEMPT, "activation": ACTIVATION, "workflow_id": WORKFLOW,
                         "assembly_job": jobs["assembly"]["id"], "archive_job": jobs["archive"]["id"], "successful_jobs": 26},
        "source_commit": SOURCE, "source_tree": TREE, "plan": PLAN_BINDING, "metadata": file_binding(args.metadata),
        "original_zip": FINAL_ARCHIVE_BINDING, "original_final_artifact": metadata["artifact"], "zip_inventory": zip_summary,
        "original_zip_member_bindings": [{"path": p, **zip_files[p]} for p in sorted(zip_files)],
        "final_receipt": file_binding(rp), "final_verdict": file_binding(file_at(receipt, "proof/verdict.json")),
        "final_proof_authentication": checked, "environment_authentication": environment,
        "source_materialization_authentication": materialization,
        "original_download_authentication_record": original_download,
        "original_download_metadata_inventories": downloaded_inventories, "original_omitted_object_index": omitted_index,
        "imported_metadata_union": [union[n] for n in sorted(union)], "shard_reports": shard_reports,
        "reviewed_git_controls": controls, "actual_loaded_parsers": loaded,
        "final_literal_contract": {**CONTRACT_BINDING, "theorems": request["contract"]["theorems"]},
        "counts": {"shards": 24, "leaves": 1272, "strict_compile_kernel_pairs": 1676, "named_axiom_reports": 11010,
                   "final_raw_proof_commands": 1472, "final_fresh_pairs": 44, "final_named_reports": 1314,
                   "final_literal_contracts": 5, "final_imported_modules": 1286, "final_source_modules": 1329,
                   "final_data_inputs": 7, "final_object_metadata_entries": 1330},
        "allowed_axioms": ALLOWED_AXIOMS,
        "new_lean_or_kernel_execution": False, "archive_code_executed": False,
        "new_object_body_reauthentication": False, "new_object_header_validation": False,
        "original_same_run_object_body_authentication_record_reconciled": True,
        "original_48_zip_download_member_metadata_reconciled": True,
        "new_full_runtime_archive_or_binary_body_rehash": False,
        "full_Erdos128_proved": False, "registered_H2_proved": False, "registered_stock_verdict": None,
        "upstream_submission_or_merge": False,
        "scope_boundary": "Only source-bound receipt authentication of the original D2 donor and rows1/4. Original source, five literal contracts, actual strict/compiler/kernel/named reports and same-run imported object metadata are bound. Runtime binaries and omitted object bodies remain original native-run attestations, not newly read payloads. No new Lean execution, wholeErdos128, registeredH2, stock or upstream acceptance.",
        "credit": "Original proof and earlier dependency authors preserved; session46fb original proof pipeline, session941d provenance/capacity review, session026b data-only receipt closeout."
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("control-root", "plan", "archive", "receipt", "metadata", "shard-reports", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--require-pass", action="store_true", help="Explicit orchestration flag; every rejection always exits nonzero.")
    args = parser.parse_args()
    if args.output.exists() or args.output.is_symlink():
        raise FileExistsError("Refusing to overwrite authentication report")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    audit = Audit()
    report = {"schema_version": 1, "session_id": SESSION, "started_at_utc": utc(),
              "status": "REJECTED_ORIGINAL_D2_RECEIPT_AUTHENTICATION", "complete": False,
              "original_d2_donor_receipt_authenticated": False, "original_rows_1_4_receipt_authenticated": False,
              "new_object_body_reauthentication": False, "new_lean_or_kernel_execution": False,
              "archive_code_executed": False, "full_Erdos128_proved": False,
              "registered_stock_verdict": None, "reader": file_binding(Path(__file__)),
              "argv": sys.argv, "require_pass_requested": args.require_pass}
    exit_code = 1
    try:
        report.update(authenticate(args, audit))
        exit_code = 0
    except Exception as error:
        report["error"] = {"type": type(error).__name__, "message": str(error), "stage": audit.stage,
                           "traceback": traceback.format_exc()}
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
    report.update(ended_at_utc=utc(), exit_code=exit_code, checks=audit.checks,
                  checked_count=len(audit.checks), failed_checks=[x for x in audit.checks if not x["passed"]],
                  partial_observations=audit.observed)
    raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    with args.output.open("xb") as output:
        output.write(raw)
    print(json.dumps({"status": report["status"], "complete": report["complete"], "exit_code": exit_code,
                      "checks": len(audit.checks), "report": byte_binding(raw)}, sort_keys=True))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
