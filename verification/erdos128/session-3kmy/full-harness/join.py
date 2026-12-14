"""Require all same-run numerical/kernel receipts before importing fresh deferred objects."""
import json
from pathlib import Path
import re
import shutil
import tarfile

from common import binding, require_binding, write_json
from bundle import context
from validate import (COMMON, WORKERS, canonical_digest, require, safe_path)


def read_json(path):
    return json.loads(Path(path).read_bytes())


def extract_bundle(folder, destination, part):
    manifest = read_json(folder / "manifest.json")
    require(manifest.get("schema_version") == 1 and manifest.get("kind") == "E128_FIN10_FULL_BUNDLE"
            and manifest.get("part") == part, "Wrong transport bundle schema")
    expected_archive = "evidence.tar.gz" if part == "receipt" else "objects.tar.gz"
    require(manifest["archive"]["path"] == expected_archive, "Unexpected archive name")
    archive = folder / expected_archive
    require_binding(archive, manifest["archive"])
    expected = manifest["files"]
    require(isinstance(expected, dict) and len(expected) < 30000, "Oversized bundle member list")
    total = 0
    for name, item in expected.items():
        safe_path(name)
        require(type(item["bytes"]) is int and 0 <= item["bytes"] <= 512_000_000, "Oversized bundle member")
        total += item["bytes"]
    require(total <= 2_000_000_000, "Oversized expanded bundle")
    destination.mkdir(parents=True, exist_ok=False)
    seen = set()
    with tarfile.open(archive, "r|gz") as source:
        for item in source:
            require(item.isfile() and item.name in expected and item.name not in seen,
                    "Unexpected, special or duplicate tar member")
            safe_path(item.name)
            require(item.size == expected[item.name]["bytes"], "Tar member size mismatch")
            seen.add(item.name)
            dest = destination / item.name
            dest.parent.mkdir(parents=True, exist_ok=True)
            count = 0
            with source.extractfile(item) as incoming, dest.open("xb") as out:
                for chunk in iter(lambda: incoming.read(1024 * 1024), b""):
                    count += len(chunk)
                    require(count <= item.size, "Tar member exceeded its bound")
                    out.write(chunk)
            require(count == item.size, "Truncated tar member")
            require_binding(dest, expected[item.name])
    require(seen == set(expected), "Incomplete bundle contents")
    return manifest


def validate_commands(proof, verdict, runtime):
    commands = read_json(proof / "commands.json")
    require(isinstance(commands, list), "Worker command log must be a list")
    for record in commands:
        for stream in ("stdout", "stderr"):
            path = safe_path(record[stream]["path"])
            require(len(path.parts) == 1, "Command byte stream escapes receipt root")
            require_binding(proof / path, record[stream])
    used, required_indexes = set(), set()
    for item in verdict["checked_common"] + verdict["checked_numerical"] + verdict["compiled"]:
        module = item["module"]
        index = item["kernel_command_index"]
        require(type(index) is int and 0 <= index < len(commands) and index not in used,
                "Missing or reused independent kernel command")
        used.add(index)
        record = commands[index]
        require(record["command"] == [runtime["checker"], "--verbose", module], "Wrong independent kernel invocation")
        output = (proof / record["stdout"]["path"]).read_bytes() + (proof / record["stderr"]["path"]).read_bytes()
        require(not re.search(rb"\berror:|sorryAx", output), "Worker independent kernel diagnostic")
        required_indexes.add(index)
        if "compile_command_index" in item:
            index = item["compile_command_index"]
            require(type(index) is int and 0 <= index < len(commands) and index not in used,
                    "Missing or reused strict compile command")
            used.add(index)
            require(index < item["kernel_command_index"], "The independent checker must follow compilation")
            record = commands[index]
            require(record["command"] == [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true",
                                           "-o", module + ".olean", module + ".lean"], "Wrong strict compiler invocation")
            output = (proof / record["stdout"]["path"]).read_bytes() + (proof / record["stderr"]["path"]).read_bytes()
            require(not re.search(rb"\b(?:error|warning):|sorryAx|declaration uses .sorry.", output),
                    "Worker strict compiler diagnostic")
            required_indexes.add(index)
    for index in required_indexes:
        record = commands[index]
        require(record["exit_code"] == 0 and not record.get("timed_out") and not record.get("launch_error")
                and record["cwd"] == verdict["build_directory"], "Worker command did not succeed in its bound build directory")
    observed = {i for i, command in enumerate(commands)
                if command["label"].startswith(("kernel-", "compile-"))}
    require(observed == required_indexes, "Unaccounted or missing proof command")
    return commands


def join_workers(request, final, runtime, build, folder, evidence):
    from run import object_record, runtime_fingerprint
    folder, evidence = folder.resolve(), evidence.resolve()
    index, report = read_json(folder / "index.json"), read_json(folder / "download-report.json")
    require(index["identity"] == report["identity"] == final["identity"]
            and report["all_original_zip_digests_matched"] is True, "Same-run download authentication missing")
    expected_keys = {part + "-" + role for role in WORKERS for part in ("receipt", "objects")}
    require(set(index["artifacts"]) == expected_keys
            and len(report["artifacts"]) == len(expected_keys)
            and {r["key"] for r in report["artifacts"]} == expected_keys, "Incomplete sixteen-worker transport coverage")
    for row in report["artifacts"]:
        require(row["artifact_id"] == index["artifacts"][row["key"]]["id"], "Artifact index/report ID mismatch")
        for name, expected in row["members"].items():
            require_binding(folder / row["key"] / name, expected)
    (evidence / "worker-artifact-index.json").write_bytes((folder / "index.json").read_bytes())
    (evidence / "worker-artifact-download-report.json").write_bytes((folder / "download-report.json").read_bytes())
    numerical_seen, deferred_seen, imports_pending, summaries = set(), set(), [], []
    for worker in request["workers"]:
        role = worker["id"]
        receipt_folder, objects_folder = folder / ("receipt-" + role), folder / ("objects-" + role)
        receipt_dir = evidence / "joined-worker-receipts" / role
        object_dir = evidence / "worker-object-imports" / role
        receipt = extract_bundle(receipt_folder, receipt_dir, "receipt")
        objects = extract_bundle(objects_folder, object_dir, "objects")
        proof = receipt_dir / "proof"
        verdict, worker_runtime = read_json(proof / "verdict.json"), read_json(proof / "runtime.json")
        require(verdict["schema_version"] == 1 and verdict["kind"] == "E128_FIN10_FULL_RECEIPT"
                and verdict["status"] == "passed" and verdict["role"] == role, "Worker did not pass its exact role")
        require(receipt["context"] == objects["context"] == context(verdict), "Receipt/object bundle context mismatch")
        for key in ("identity", "request", "source_commit", "source_tree", "runtime_fingerprint_sha256", "legacy_basis_sha256"):
            require(verdict[key] == final[key], "Cross-run/request/source/runtime/basis worker: " + key)
        require(verdict["runtime_fingerprint"] == runtime_fingerprint(worker_runtime) == runtime_fingerprint(runtime)
                and canonical_digest(verdict["runtime_fingerprint"]) == verdict["runtime_fingerprint_sha256"],
                "Worker binary/package/Mathlib fingerprint mismatch")
        require_binding(proof / "runtime.json", verdict["runtime"])
        require_binding(proof / "request.json", final["request"])
        require(read_json(proof / "request.json") == request, "Worker raw frozen request differs")
        require(verdict["legacy_basis_unchanged_at_completion"] is True, "Worker did not recheck its basis at completion")
        require(canonical_digest(read_json(proof / "legacy-basis.json")) == final["legacy_basis_sha256"],
                "Worker complete imported source/object basis digest mismatch")
        require(verdict["historical_boundaries"] == request["historical_boundaries"]
                and verdict["ordinary_reuse"]["historical_old_raw_compile_log_boundary"] is False,
                "Historical raw-log limitation was not preserved")
        require([r["module"] for r in verdict["checked_common"]] == list(COMMON)
                and [r["module"] for r in verdict["checked_numerical"]] == worker["numerical"]
                and [r["module"] for r in verdict["compiled"]] == worker["deferred"], "Worker checked/compiled wrong modules")
        require(verdict["current_kernel_checks"] == 8 + len(worker["numerical"]) + len(worker["deferred"])
                and verdict["strict_compile_count"] == len(worker["deferred"]), "Worker coverage counters disagree")
        validate_commands(proof, verdict, worker_runtime)
        for checked in verdict["checked_common"] + verdict["checked_numerical"]:
            expected = object_record(build, checked["module"])
            require({k: checked[k] for k in ("module", "source", "files")} == expected,
                    "Worker kernel checked different source/object bytes")
        require(objects["object_modules"] == verdict["compiled"], "Object bundle lacks the exact strict/kernel records")
        expected_files = {}
        for checked in verdict["compiled"]:
            module = checked["module"]
            require(module not in deferred_seen and binding(build / (module + ".lean")) == checked["source"],
                    "Duplicate deferred module or current source mismatch")
            deferred_seen.add(module)
            require(module + ".olean" in checked["files"], "Deferred primary object missing")
            for name, expected in checked["files"].items():
                require(name in {module + s for s in (".olean", ".olean.private", ".olean.server", ".ir")}
                        and name not in expected_files and not (build / name).exists(), "Unexpected or stale deferred object")
                require_binding(object_dir / name, expected)
                expected_files[name] = expected
                imports_pending.append((object_dir / name, build / name, expected))
        require(objects["files"] == expected_files, "Objects bundle contains unapproved or omitted files")
        require(numerical_seen.isdisjoint(worker["numerical"]), "Duplicate numerical kernel coverage")
        numerical_seen.update(worker["numerical"])
        summaries.append({"role": role, "status": "passed", "numerical_kernels": len(worker["numerical"]),
                          "strict_deferred_compiles_and_kernels": len(worker["deferred"]),
                          "receipt_manifest": binding(receipt_folder / "manifest.json"),
                          "object_manifest": binding(objects_folder / "manifest.json"),
                          "verdict": binding(proof / "verdict.json"), "commands": binding(proof / "commands.json")})
    require(len(numerical_seen) == 1890 and len(deferred_seen) == 247, "Incomplete donor numerical closure")
    # No deferred object enters the final import path until every one of the sixteen receipts passes.
    for source, dest, expected in imports_pending:
        shutil.copyfile(source, dest)
        require_binding(dest, expected)
    result = {"status": "all_same_run_workers_authenticated", "identity": final["identity"],
              "request": final["request"], "source_commit": final["source_commit"],
              "runtime_fingerprint_sha256": final["runtime_fingerprint_sha256"],
              "legacy_basis_sha256": final["legacy_basis_sha256"],
              "unique_numerical_kernels": 1890, "fresh_deferred_compiles_and_kernels": 247,
              "same_original_common_objects": 8, "workers": summaries,
              "old_951_raw_compile_logs_reauthenticated": False,
              "worker_raw_receipts_retained_in_original_same_run_artifacts": True,
              "imported_object_files": {dest.name: expected for _, dest, expected in imports_pending}}
    write_json(evidence / "joined-worker-authentication.json", result)
    return result
