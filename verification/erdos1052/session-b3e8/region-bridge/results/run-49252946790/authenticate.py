#!/usr/bin/env python3
"""Authenticate the actual regional gate's logs, archive, sources and native objects.

No Lean execution, Git ref mutation, or workflow dispatch occurs.
"""

import hashlib
import io
import json
import re
import stat
import tarfile
import zipfile
from pathlib import Path, PurePosixPath


ROOT = Path(__file__).resolve().parent
PACKAGE = next(parent for parent in ROOT.parents
               if (parent / "RegionBridgeTypeGuardB3e8.lean").is_file()
               and (parent / "gate-manifest.json").is_file())
HEAD = "47778492e197718d5de894c722dbc5f36d6c8190"
RUN, JOB, ARTIFACT = 49252946790, 151527344980, 16733619355
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKS = 0


def need(value, name):
    global CHECKS
    if not value:
        raise RuntimeError(name)
    CHECKS += 1


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def rec(data):
    return {"bytes": len(data), "sha256": sha(data), "git_blob": blob(data)}


def bound(data, entry, name):
    need(len(data) == entry["bytes"] and sha(data) == entry["sha256"], name)
    if "git_blob" in entry:
        need(blob(data) == entry["git_blob"], name + " Git blob")


def safe_name(name):
    path = PurePosixPath(name)
    need(not path.is_absolute() and ".." not in path.parts and "\\" not in name,
         "safe archive name: " + name)


def main():
    need(__debug__, "optimized Python is not permitted")
    run = json.loads((ROOT / "run.json").read_text())
    jobs = json.loads((ROOT / "jobs.json").read_text())
    artifacts = json.loads((ROOT / "artifacts.json").read_text())
    need(run["id"] == RUN and run["head_sha"] == HEAD and run["run_attempt"] == 1 and
         run["status"] == "completed" and run["conclusion"] == "success", "actual successful run identity")
    need(run["path"] == ".github/workflows/e1052-region-bridge-b3e8.yml", "actual workflow path")
    job = next(j for j in jobs["jobs"] if j["id"] == JOB)
    need(job["run_id"] == RUN and job["head_sha"] == HEAD and job["conclusion"] == "success" and
         job["status"] == "completed", "actual successful job identity")
    need(all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"]),
         "all actual workflow steps succeeded")
    artifact = next(a for a in artifacts["artifacts"] if a["id"] == ARTIFACT)
    need(artifact["name"] == "region-bridge-b3e8-result-49252946790-1" and
         artifact["workflow_run"]["id"] == RUN and artifact["workflow_run"]["head_sha"] == HEAD,
         "artifact workflow binding")
    zipped = (ROOT / "artifact.zip").read_bytes()
    need(len(zipped) == artifact["size_in_bytes"] and
         "sha256:" + sha(zipped) == artifact["digest"], "full actual ZIP size/digest")
    log = (ROOT / "joblog.txt").read_text()
    lines = [re.sub(r"^\ufeff?\d{4}-\d\d-\d\dT[0-9:.]+Z ", "", line) for line in log.splitlines()]
    index_marker = "H3_REGION_BRIDGE_EVIDENCE_INDEX_JSON="
    part_marker = "H3_REGION_BRIDGE_EVIDENCE_CHUNK_JSON="
    indices = [json.loads(s[len(index_marker):]) for s in lines if s.startswith(index_marker)]
    parts = [json.loads(s[len(part_marker):]) for s in lines if s.startswith(part_marker)]
    need(len(indices) == 1 and len(parts) == indices[0]["part_count"] == 11, "one index and all11 actual chunks")
    index = indices[0]
    raw = b""
    for i, part in enumerate(parts):
        data = part["data"].encode("ascii")
        need(part["part_index"] == i and part["start_byte"] == len(raw) and
             part["part_count"] == len(parts), "ordered contiguous chunk")
        need(len(data) == part["chunk_bytes"] and sha(data) == part["chunk_sha256"], "chunk byte hash")
        need(part["envelope_bytes"] == index["envelope_bytes"] and
             part["envelope_sha256"] == index["envelope_sha256"], "chunk envelope identity")
        need({k: v for k, v in part.items() if k != "data"} == index["parts"][i], "chunk index/header identity")
        raw += data
    need(len(raw) == index["envelope_bytes"] and sha(raw) == index["envelope_sha256"], "full envelope hash")
    payload = json.loads(raw)
    transport = json.loads(payload["evidence-transport.json"])
    need(len(payload) == transport["file_count"] + 1 == 73, "complete log text count")
    selected = {key: payload[key] for key in transport["files"]}
    selected_bytes = json.dumps(selected, sort_keys=True, ensure_ascii=True, separators=(",", ":")).encode("ascii")
    need(len(selected_bytes) == transport["indexed_payload_bytes"] and
         sha(selected_bytes) == transport["indexed_payload_sha256"], "indexed canonical JSON hash")
    for name, entry in transport["files"].items():
        bound(payload[name].encode("utf-8"), entry, "transported " + name)
    files, inventory = {}, []
    with zipfile.ZipFile(io.BytesIO(zipped)) as archive:
        need(len({m.filename for m in archive.infolist()}) == len(archive.infolist()), "no repeated ZIP names")
        for member in archive.infolist():
            safe_name(member.filename)
            need(not stat.S_ISLNK(member.external_attr >> 16), "no ZIP links")
            if member.is_dir():
                continue
            data = archive.read(member)
            need(len(data) == member.file_size, "complete ZIP member")
            files[member.filename] = data
            inventory.append({"path": member.filename, "crc32": member.CRC, **rec(data)})
    for name, text in payload.items():
        need(files[name] == text.encode("utf-8"), "ZIP/log exact byte identity: " + name)
    need(json.loads(files["evidence-chunk-index.json"]) == index, "ZIP/log exact chunk index")
    need(not any(name.startswith("failure-") for name in files), "no actual failed stage")
    manifest = json.loads(files["gate-manifest.json"])
    binding = json.loads(files["source-binding.json"])
    status = json.loads(files["status.json"])
    need(files["gate-manifest.json"] == (PACKAGE / "gate-manifest.json").read_bytes(), "reviewed manifest bytes")
    need(files["workflow.yml"] == (PACKAGE / "workflow.yml").read_bytes(), "reviewed workflow bytes")
    need(binding["harness_commit"] == HEAD and str(binding["github_run_id"]) == str(RUN) and
         str(binding["github_run_attempt"]) == "1", "hosted exact source/run binding")
    need(binding["verified_prefix_commit"] == "ab2c89cdaefefead0c0eb674a718757d1d0bbbfa",
         "previously accepted prefix input commit")
    for name, entry in manifest["package_files"].items():
        key = "modules/" + name if name.endswith(".lean") else name
        bound(files[key], entry, "package source: " + name)
        bound(files[key], binding["package_files"][name], "hosted source: " + name)
        need(files[key] == (PACKAGE / name).read_bytes(), "reviewed source unchanged: " + name)
    for field, name in [("driver_sha256", "check.py"), ("gate_manifest_sha256", "gate-manifest.json"),
                        ("workflow_sha256", "workflow.yml")]:
        need(sha(files[name]) == binding[field], "source acceptance binding: " + field)
    need(status["status"] == "REGIONAL_BRIDGE_CONDITIONAL_VERIFIED", "actual conditional regional verdict")
    for key in ["canonical_H3_definition_checked", "expanded_rejection_premise_checked",
                "pointwise_row_cover_checked", "both_original_inline_regional_H3_contracts_checked",
                "all_regional_row_premises_remain_explicit", "conditional_prefix_compiled",
                "conditional_prefix_kernel_replayed", "regional_bridge_compiled", "regional_bridge_kernel_replayed",
                "type_guard_compiled", "type_guard_kernel_replayed", "strict_warning_check",
                "synchronous_elaboration", "single_thread"]:
        need(status[key] is True, "actual verified gate: " + key)
    need(status["bridge_declarations_audited"] == 5 and status["independent_guard_theorems"] == 6 and
         status["original_mode_row_obligations_in_exact_prefix"] == 922, "complete intended declarations and scope")
    need(status["concrete_row_closures_supplied"] == 0 and status["full_H3_proof"] is False and
         status["stock_verdict"] is None, "conditional scope only")
    for field, name in [("commands_sha256_at_acceptance", "commands.json"),
                        ("source_binding_sha256", "source-binding.json"), ("guard_source_sha256", "guard-source.json"),
                        ("dependency_pins_sha256", "dependency-pins.json"), ("native_imports_sha256", "native-imports.json"),
                        ("memory_policy_sha256", "memory-policy.json")]:
        need(sha(files[name]) == status[field], "acceptance receipt hash: " + field)
    canonical_by_path = {r["repository_path"]: r for r in binding["canonical_inputs"]}
    for entry in manifest["upstream_inputs"]:
        recorded = canonical_by_path[entry["path"]]
        need(recorded["git_blob"] == entry["git_blob"], "canonical input recorded Git blob")
        if entry["path"].startswith("reductions/"):
            stem = PurePosixPath(entry["path"]).stem
            key = "canonical-sources/R_" + re.sub(r"[^A-Za-z0-9]", "_", stem) + ".lean"
        elif entry["path"].startswith("tools/"):
            key = "canonical-sources/" + PurePosixPath(entry["path"]).name
        else:
            continue
        bound(files[key], recorded, "archived canonical source " + entry["path"])
    bound(files["canonical-parent.lean"], manifest["canonical_parent_binding"], "exact original canonical H3 source")
    pins = json.loads(files["dependency-pins.json"])
    need(pins["formal_commit"] == manifest["formal_commit"] and
         pins["mathlib_commit"] == manifest["mathlib_commit"], "toolchain dependency pins")
    need(manifest["lean_version"] in files["lean-version.stdout"].decode() and
         manifest["lean_commit"] in files["lean-version.stdout"].decode(), "actual Lean identity")
    compiler_archive = json.loads(files["compiler-archive.json"])
    need(compiler_archive["sha256"] == manifest["lean_archive_sha256"] and
         compiler_archive["bytes"] == 570405234, "official compiler archive identity")
    commands = json.loads(files["commands.json"])
    need(len(commands) == len({c["name"] for c in commands}) == 13, "all13 unique actual commands")
    streamed = 0
    peaks = {}
    for command in commands:
        need(command["exit_code"] == 0, "actual command exit: " + command["name"])
        for field in ["stdout", "stderr", "resources"]:
            entry = command[field]
            name = PurePosixPath(entry["path"]).name
            need(name in transport["files"], "every actual stream was transported")
            bound(files[name], entry, "raw command stream " + name)
            streamed += 1
        maximum = re.findall(r"Maximum resident set size \(kbytes\): (\d+)",
                             files[PurePosixPath(command["resources"]["path"]).name].decode())
        need(len(maximum) == 1, "one recorded GNU-time RSS maximum")
        peaks[command["name"]] = int(maximum[0])
        need(command["executed_argv"][0:2] == ["/usr/bin/time", "-v"] and
             "timeout" in command["executed_argv"] and "--kill-after=30s" in command["executed_argv"],
             "real bounded command wrapper")
    need(streamed == transport["validated_command_streams"] == 39, "all39 exact raw streams")
    objects = json.loads(files["module-objects.json"])
    all_audits, proof_times = [], []
    for module in manifest["compile_order"]:
        entry = objects[module]
        need(entry["strict_compile_passed"] and entry["kernel_replay_passed"], "actual module verdict")
        source = files["modules/" + module + ".lean"]
        bound(source, entry["source"], "actual compiled source")
        need(len(entry["objects"]) == 1, "one actual native object for module")
        for native in entry["objects"]:
            bound(files["modules/" + PurePosixPath(native["path"]).name], native, "full native object bytes")
        compile_cmd = next(c for c in commands if c["name"] == "compile-" + module)
        replay = next(c for c in commands if c["name"] == "kernel-" + module)
        need(compile_cmd["argv"][:6] == ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--json", "-o"] and
             len(compile_cmd["argv"]) == 8, "exact strict compiler flags")
        need(compile_cmd["timeout_seconds"] == replay["timeout_seconds"] == 1200, "original proof time bounds")
        need(replay["argv"] == ["leanchecker", "-v", module], "separate actual kernel replay")
        need(files["compile-" + module + ".stderr"] == files["kernel-" + module + ".stderr"] == b"",
             "clean compile and kernel stderr")
        need("replaying " + module in files["kernel-" + module + ".stdout"].decode().splitlines(), "actual replay marker")
        messages = [json.loads(line) for line in files["compile-" + module + ".stdout"].decode().splitlines() if line]
        names = []
        for message in messages:
            need(message["severity"] == "information" and message["pos"]["column"] == 0 and
                 PurePosixPath(message["fileName"]).name == module + ".lean", "exact-position informational diagnostic")
            n = message["pos"]["line"]
            source_line = source.decode().splitlines()[n - 1]
            need(source_line.startswith("#print axioms "), "actual source audit statement")
            name = source_line.removeprefix("#print axioms ")
            report = " ".join(message["data"].split())
            match = re.fullmatch("'" + re.escape(name) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", report)
            need(match is not None, "exact named axiom report")
            axioms = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
            need(axioms <= ALLOWED, "only standard allowed axioms")
            names.append(name)
            all_audits.append({"module": module, "name": name, "source_line": n,
                               "axioms": sorted(axioms), "report": report})
        need(names == manifest["required_axiom_reports"][module], "complete expected named diagnostic set")
        proof_times.append({"module": module, "compile_seconds": compile_cmd["elapsed_seconds"],
                            "kernel_seconds": replay["elapsed_seconds"],
                            "compile_maximum_resident_kib": peaks["compile-" + module],
                            "kernel_maximum_resident_kib": peaks["kernel-" + module]})
    need(all_audits == status["axiom_audits"] and len(all_audits) == 16 and
         len({a["name"] for a in all_audits}) == 16, "all16 actual axiom audits exactly reconciled")
    native_inputs, native_inventory = {}, []
    with tarfile.open(fileobj=io.BytesIO(files["native-imports.tar.gz"]), mode="r:gz") as archive:
        for member in archive.getmembers():
            safe_name(member.name)
            need(not member.issym() and not member.islnk(), "no native archive links")
            if member.isdir():
                continue
            need(member.isfile() and member.name not in native_inputs, "unique regular native member")
            data = archive.extractfile(member).read()
            need(len(data) == member.size, "complete canonical native member")
            native_inputs[member.name] = data
            native_inventory.append({"path": member.name, **rec(data)})
    native = json.loads(files["native-imports.json"])
    need(len(native_inputs) == len(native) == 24, "all24 native canonical imports")
    for entry in native:
        matches = [data for name, data in native_inputs.items()
                   if PurePosixPath(name).name == PurePosixPath(entry["path"]).name]
        need(len(matches) == 1, "unique canonical native import name")
        bound(matches[0], entry, "canonical native object hash")
    memory = json.loads(files["memory-policy.json"])
    need(memory["explicit_Lean_M_option"] is None and memory["compile_and_kernel_timeout_seconds"] == 1200,
         "documented original no-M Mathlib policy")
    text_files = {}
    for name, data in files.items():
        if name.endswith((".olean", ".olean.private", ".olean.server", ".tar.gz")):
            continue
        text = data.decode("utf-8", errors="strict")
        need("\0" not in text and text.encode("utf-8") == data, "complete text UTF-8 roundtrip")
        text_files[name] = text
    for name, value in [("archive-inventory.json", inventory), ("native-archive-inventory.json", native_inventory),
                        ("log-text-receipts.json", payload), ("full-text-receipts.json", text_files),
                        ("transport-index.json", index)]:
        (ROOT / name).write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    summary = {
        "schema": "e1052-actual-region-bridge-artifact-review-v1", "session_id": "sess-20261214-0606-b3e8",
        "status": "ACTUAL_REGIONAL_BRIDGE_SOURCE_COMMAND_AXIOM_ARCHIVE_RECONCILIATION_PASSED",
        "run_id": RUN, "job_id": JOB, "run_attempt": 1, "source_commit": HEAD,
        "artifact_id": ARTIFACT, "artifact_bytes": len(zipped), "artifact_sha256": sha(zipped),
        "zip_members_authenticated": len(files), "zip_uncompressed_bytes": sum(map(len, files.values())),
        "native_canonical_inputs": len(native), "compiled_modules": 3, "kernel_replays": 3,
        "axiom_reports": len(all_audits), "commands": len(commands), "raw_streams_authenticated": streamed,
        "log_chunks": len(parts), "envelope_bytes": len(raw), "envelope_sha256": sha(raw),
        "transport_indexed_text_files": transport["file_count"], "all_archived_text_files": len(text_files),
        "exact_prefix_bytes": 485623, "exact_bridge_bytes": 7124, "exact_guard_bytes": 7317,
        "bridge_declarations_audited": 5, "independent_guard_theorems": 6,
        "proof_commands": proof_times, "hosted_stage_elapsed_seconds": sum(c["elapsed_seconds"] for c in commands),
        "fulltext_bundle": rec((ROOT / "full-text-receipts.json").read_bytes()),
        "archive_inventory": rec((ROOT / "archive-inventory.json").read_bytes()),
        "native_inventory": rec((ROOT / "native-archive-inventory.json").read_bytes()),
        "source_reviewed_package_manifest": rec(files["gate-manifest.json"]),
        "strict_compile_warning_checks": True, "all_original_regional_premises_explicit": True,
        "mathlib_explicit_M_option": None, "local_new_Lean_execution": False,
        "Git_refs_changed": False, "concrete_row_closures_supplied": 0,
        "full_H3_proof": False, "stock_verdict": None, "checks": CHECKS,
    }
    (ROOT / "actual-review.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print(json.dumps(summary, indent=2), flush=True)


if __name__ == "__main__":
    main()
