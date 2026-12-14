"""Authenticate only the original row682 run and its actual ZIP/log evidence.

Read-only inputs: terminal run/jobs/artifacts API JSON, full raw job log and
both original artifact ZIPs. No network, Lean execution or Git mutation.
A complete authentication of a failed run remains a failed proof.
"""
from __future__ import annotations
import argparse
import base64
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import sys
import zipfile

PINS = json.loads("{\"run_id\":49238259127,\"job_id\":151478266150,\"attempt\":1,\"activation\":\"cdcb4f21cbe0a65d0e06c3c783770f45901c3658\",\"request\":{\"contract\":{\"bytes\":1734,\"commit\":\"844b270e0d825cfff94f09a57b7a5082279b719a\",\"git_blob\":\"cc08b953f96a8ae7f25a636bc5e2842ba4a4d6ad\",\"path\":\"verification/erdos1052/session-qx4d/row682/independent-contract/Row682Contract.lean\",\"sha256\":\"046005ff118cd8a418549ea67114f35bca773ca2ecfac79f47279b3624e37076\"},\"control_blobs\":{\".github/workflows/e1052-row682-qx4d.yml\":\"4fc3a88645cd7eeb24b488e5af9bd6af745bfee6\",\"verification/erdos1052/session-qx4d/row682/check.py\":\"181d2766432daf8ebddf53fab3021b9a9eccafa9\",\"verification/erdos1052/session-qx4d/row682/export.py\":\"568bfdde4f8d692352f753686ff354d3cb4e59b5\",\"verification/erdos1052/session-qx4d/row682/generation/GenerateRow682.lean\":\"73bec8509db4c700059a96dbeb06eea807266fa8\",\"verification/erdos1052/session-qx4d/row682/generation/generate_modules.py\":\"96ea38ea0ce0bab17b35b8a62bbb33ccb0dab9aa\",\"verification/erdos1052/session-qx4d/row682/setup_runtime.py\":\"11737d36dc7cdc7b9a5f1242b7f0a6db5030fa9a\",\"verification/erdos1052/session-qx4d/row682/verify.py\":\"c9f4217694fffe739d449530ba513a704cc8c6be\"},\"enabled\":true,\"inputs\":[{\"bytes\":350975,\"git_blob\":\"900aa63f3c5c4f730f6bd0cf57e7bcab624fd965\",\"module\":\"PureNumericDefault\",\"path\":\"PureNumericDefault.lean\",\"repository_path\":\"lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean\",\"sha256\":\"a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c\"},{\"bytes\":10183,\"git_blob\":\"99f5e92b51879b5abea45d88790fe29eb2442891\",\"module\":\"lemmas.H3ResidualF2f3.Composition\",\"path\":\"lemmas/H3ResidualF2f3/Composition.lean\",\"repository_path\":\"lemmas/H3ResidualF2f3/Composition.lean\",\"sha256\":\"ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b\"},{\"bytes\":3935,\"git_blob\":\"e39ffdc48eb1df5529125e4c224eaedcd7fee6df\",\"module\":\"lemmas.H3SegmentedF2f3.Adapter\",\"path\":\"lemmas/H3SegmentedF2f3/Adapter.lean\",\"repository_path\":\"lemmas/H3SegmentedF2f3/Adapter.lean\",\"sha256\":\"3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f\"},{\"bytes\":1104,\"git_blob\":\"2ed16c11d86d6d6350a059144aa5463797b87e40\",\"path\":\"original/CellOrdinary16381.lean\",\"repository_path\":\"lemmas/E1052H3Ced9/remaining/CellOrdinary16381.lean\",\"sha256\":\"30b92412c6c316a90f1315187363d8dda973662b66318bdcc428074ff52251fe\"}],\"original_source_commit\":\"61fa3e91347285df3e135ed9ecc204f34b9a0f56\",\"resources\":{\"command_seconds\":300,\"compiler_threads\":1,\"encoded_actions\":704,\"maximum_segments\":32,\"memory_mib\":3500,\"segment_fuel\":32},\"schema\":\"e1052-row682-source-segmented-v1\",\"session\":\"sess-20261214-0559-qx4d\",\"source_commit\":\"7168ca0b692014490ba727e20b6c112b398f6fb8\",\"verifier\":{\"bytes\":26176,\"git_blob\":\"c9f4217694fffe739d449530ba513a704cc8c6be\",\"sha256\":\"d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044\"}},\"request_sha256\":\"028b3aea5ccee92bb541061a83ce55286f304fbb67d798c95625ae814c2999a3\",\"source_claim\":\"7168ca0b692014490ba727e20b6c112b398f6fb8\",\"original\":\"61fa3e91347285df3e135ed9ecc204f34b9a0f56\",\"archive_sha256\":\"890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235\",\"archive_bytes\":570405234,\"compiler_commit\":\"819816b2e0a3bf405af45ae5c7af2491d8f5bee6\",\"workflow\":\".github/workflows/e1052-row682-qx4d.yml\",\"prefix\":\"verification/erdos1052/session-qx4d/row682\",\"helper_axioms\":[\"H3ResidualF2f3.residual_singleton\",\"H3ResidualF2f3.child_splice\",\"H3ResidualF2f3.decode_succ\",\"H3ResidualF2f3.advance_preserves_residual\",\"H3ResidualF2f3.compose_segments\",\"H3ResidualF2f3.decode_of_advance\",\"H3ResidualF2f3.decode_of_segment_and_residual\",\"H3ResidualF2f3.run_of_residual\",\"H3ResidualF2f3.run_of_advance\",\"H3ResidualF2f3.test_of_residual\",\"H3ResidualF2f3.test_of_advance\",\"H3SegmentedF2f3.cachedAdvance_eq\",\"H3SegmentedF2f3.checkSegment_sound\",\"H3SegmentedF2f3.checkSegment_preserves_residual\"]}")

class ReconciliationFailure(RuntimeError):
    pass

def need(test, why):
    if not test:
        raise ReconciliationFailure(why)

def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def digest_file(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(part)
    return {"bytes": path.stat().st_size, "sha256": h.hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def safe_path(name):
    p = PurePosixPath(name)
    need(isinstance(name, str) and name and not p.is_absolute()
         and ".." not in p.parts and "." not in p.parts
         and "\\" not in name and "\0" not in name and str(p) == name,
         "Unsafe/noncanonical evidence path: " + repr(name))
    return name

def native_part(name):
    return re.search(r"(?:\.olean(?:\.[A-Za-z0-9_-]+)*|\.ilean|\.ir(?:\.[A-Za-z0-9_-]+)*)$", name) is not None

def zip_inventory(path, artifact):
    actual = digest_file(path)
    need(actual["bytes"] == artifact["size_in_bytes"], "Artifact ZIP byte count differs")
    need(artifact.get("digest") == "sha256:" + actual["sha256"], "Artifact ZIP SHA256 differs")
    zf = zipfile.ZipFile(path)
    files = {}
    for info in zf.infolist():
        name = info.filename.rstrip("/") if info.is_dir() else info.filename
        safe_path(name)
        need((info.external_attr >> 16) & 0o170000 != 0o120000, "Artifact contains a symlink")
        if info.is_dir():
            continue
        need(name not in files, "Duplicate ZIP member: " + name)
        h, count = hashlib.sha256(), 0
        with zf.open(info) as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(block)
                count += len(block)
        need(count == info.file_size, "ZIP member size differs")
        files[name] = {"bytes": count, "sha256": h.hexdigest()}
    return zf, files, actual

def exports(log):
    stages = {}
    for line in log.decode("utf-8").splitlines():
        match = re.search(r"\bROW682_TEXT_EXPORT_(BEGIN|CHUNK|END) (\{.*\})$", line)
        if not match:
            continue
        kind, value = match.group(1), json.loads(match.group(2))
        stage = value["stage"]
        need(stage in ("prepared", "complete"), "Unexpected export stage")
        state = stages.setdefault(stage, {"chunks": []})
        if kind == "CHUNK":
            state["chunks"].append(value)
        else:
            key = kind.lower()
            need(key not in state, "Duplicate export envelope")
            state[key] = value
    need(set(stages) == {"prepared", "complete"}, "Missing prepared or complete export")
    recovered = {}
    for stage, state in stages.items():
        begin = state.get("begin")
        need(begin == state.get("end") and isinstance(begin, dict), "Missing/mismatched export envelope")
        need(begin["schema"] == "e1052-row682-text-transport-v1"
             and begin["encoding"] == "gzip+base64"
             and begin["native_acceptance_inferred"] is False, "Wrong export semantics")
        parts = state["chunks"]
        need([x["index"] for x in parts] == list(range(begin["parts"])), "Missing/duplicate/reordered chunks")
        compressed = base64.b64decode("".join(x["data"] for x in parts), validate=True)
        raw = gzip.decompress(compressed)
        for data, expected in ((compressed, begin["compressed"]), (raw, begin["payload"])):
            need(len(data) == expected["bytes"] and hashlib.sha256(data).hexdigest() == expected["sha256"],
                 "Export compressed/raw byte binding differs")
        payload = json.loads(raw)
        need(payload["schema"] == "e1052-row682-complete-text-export-v1"
             and payload["session"] == "sess-20261214-0559-qx4d"
             and payload["stage"] == stage and payload["native_acceptance_inferred"] is False,
             "Wrong payload provenance")
        files, excluded = {}, {}
        need(len(payload["files"]) == begin["files"]
             and len(payload["binary_artifact_entries"]) == begin["binary_entries"], "Payload counts differ")
        for item in payload["files"]:
            name = safe_path(item["path"])
            need(name not in files and not name.startswith("exports/"), "Duplicate/recursive text path")
            data = base64.b64decode(item["base64"], validate=True)
            need(len(data) == item["bytes"] and hashlib.sha256(data).hexdigest() == item["sha256"],
                 "Exported file binding differs: " + name)
            data.decode("utf-8")
            files[name] = data
        for item in payload["binary_artifact_entries"]:
            name = safe_path(item["path"])
            need(name not in files and name not in excluded, "Duplicate binary/text path")
            excluded[name] = item
        recovered[stage] = {"files": files, "excluded": excluded, "envelope": begin,
                            "compressed": compressed, "raw": raw}
    return recovered

def artifact_record(artifacts, stage):
    name = f"e1052-row682-{stage}-qx4d-{PINS['run_id']}-{PINS['attempt']}"
    matches = [a for a in artifacts["artifacts"] if a["name"] == name]
    need(len(matches) == 1, "Missing/duplicate exact " + stage + " artifact")
    a = matches[0]
    need(not a["expired"] and a["workflow_run"]["id"] == PINS["run_id"]
         and a["workflow_run"]["head_sha"] == PINS["activation"], "Artifact run identity differs")
    return a

def literal_type(text, name):
    matches = re.findall(r"\btheorem\s+" + re.escape(name) + r"\s*:\s*(.*?)\s*:=", text, re.S)
    need(len(matches) == 1, "Missing/duplicate literal theorem type: " + name)
    value = matches[0]
    for a, b in (("WitegForest.Mode.ordinary", ".ordinary"),
                 ("WitegRejectedCover.", ""), ("WitegNumericInstructions.", ""),
                 ("WitegForest.", "")):
        value = value.replace(a, b)
    return re.sub(r"\s+", "", value)

def check_runtime_report(files):
    install = json.loads(files["setup/runtime-install.json"])
    need(install["status"] == "passed" and install["archive_authenticated"] is True
         and install["archive_bytes"] == PINS["archive_bytes"]
         and install["archive_sha256"] == PINS["archive_sha256"], "Runtime installation did not authenticate archive")
    raw = files["setup/runtime-manifest.json"]
    runtime = json.loads(raw)
    need(runtime["schema_version"] == 1 and runtime["toolchain"] == "leanprover/lean4:v4.33.1"
         and runtime["compiler_commit"] == PINS["compiler_commit"]
         and runtime["release_sha256"] == PINS["archive_sha256"], "Runtime manifest identity differs")
    names = [x["path"] for x in runtime["files"]]
    need(len(names) == len(set(names)) and "lib/lean/Init.olean" in names, "Runtime inventory missing/duplicated")
    binaries = {"bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
                "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0"}
    by_name = {x["path"]: x for x in runtime["files"]}
    for name, digest in binaries.items():
        need(by_name[name]["sha256"] == digest and by_name[name]["kind"] == "file", "Runtime binary report differs")
    for name in ("prepared/runtime-manifest.json", "proof/runtime-manifest.json"):
        if name in files:
            need(files[name] == raw, "A runtime manifest copy differs")
    return {"reported_archive_authenticated": True, "runtime_files_and_symlinks": len(names),
            "runtime_manifest": binding(raw),
            "init_ir_sig_entries": [x for x in runtime["files"] if x["path"].endswith(".ir.sig")],
            "runtime_binary_bodies_independently_hashed_by_collector": False,
            "limitation": "The evidence ZIP contains runtime manifests/reports, not SDK executable/shared-library/Init bodies. The pinned producer authenticated and rehashed those bodies; this collector does not independently authenticate or execute them."}

def command_streams(files, prefix, records):
    checked = []
    for number, command in enumerate(records):
        need(command["index"] == number, "Command index gap")
        row = {"index": number, "label": command["label"], "status": command["status"],
               "exit_code": command.get("exit_code"), "failure_reason": command.get("failure_reason"),
               "streams": {}}
        for kind in ("stdout", "stderr", "resources"):
            pin = command.get(kind)
            if pin is None:
                need(command["status"] != "passed", "Passed command has no " + kind)
                continue
            path = prefix + "/" + safe_path(pin["path"])
            need(path in files, "Missing raw command stream: " + path)
            data = files[path]
            need(len(data) == pin["bytes"] and hashlib.sha256(data).hexdigest() == pin["sha256"],
                 "Command stream byte binding differs")
            row["streams"][kind] = {"path": path, **binding(data)}
        checked.append(row)
    return checked

def main():
    p = argparse.ArgumentParser()
    for name in ("run", "jobs", "artifacts", "job-log", "prepared-zip", "complete-zip", "output"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    output = args.output.resolve()
    need(not output.exists(), "Refusing to replace existing reconciliation")
    output.mkdir(parents=True)
    result = {"schema": "e1052-row682-authenticated-reconciliation-v1",
              "session": "sess-20261214-0559-qx4d", "run_id": PINS["run_id"],
              "job_id": PINS["job_id"], "attempt": PINS["attempt"], "activation": PINS["activation"],
              "authentication_status": "failed", "native_row_verified": False,
              "registered_H3_proved": False, "root_proved": False, "stock_verdict": None,
              "collector_executes_Lean": False, "collector_writes_Git": False,
              "started_utc": datetime.now(timezone.utc).isoformat()}
    opened = []
    try:
        api = {}
        for key in ("run", "jobs", "artifacts"):
            data = getattr(args, key).read_bytes()
            (output / (key + ".json")).write_bytes(data)
            api[key] = json.loads(data)
        log = args.job_log.read_bytes()
        (output / "raw-job.log").write_bytes(log)
        result["raw_job_log"] = binding(log)
        run = api["run"]
        need(run["id"] == PINS["run_id"] and run["run_attempt"] == PINS["attempt"]
             and run["head_sha"] == PINS["activation"] and run["path"] == PINS["workflow"]
             and run["status"] == "completed" and run["event"] == "push"
             and run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052",
             "Wrong or nonterminal actual run")
        jobs = [j for j in api["jobs"]["jobs"] if j["id"] == PINS["job_id"]]
        need(len(jobs) == 1 and jobs[0]["run_id"] == PINS["run_id"]
             and jobs[0]["status"] == "completed", "Wrong or nonterminal actual job")
        job = jobs[0]
        decoded = exports(log)
        artifact_reports = {}
        zip_data = {}
        for stage in ("prepared", "complete"):
            artifact = artifact_record(api["artifacts"], stage)
            zf, members, actual = zip_inventory(getattr(args, stage + "_zip"), artifact)
            opened.append(zf)
            export = decoded[stage]
            seen = set(export["files"]) | set(export["excluded"])
            expected = {n for n in members if not n.startswith("exports/")}
            need(seen == expected, "Export does not inventory entire " + stage + " snapshot")
            for name, data in export["files"].items():
                need(members[name] == {k: binding(data)[k] for k in ("bytes", "sha256")},
                     "Actual ZIP text differs from authenticated log export: " + name)
                target = output / ("authenticated-" + stage) / name
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(data)
            for name, pin in export["excluded"].items():
                need(members[name] == {k: pin[k] for k in ("bytes", "sha256")},
                     "Actual native/binary ZIP body differs: " + name)
            if stage == "complete":
                for earlier in ("prepared", "complete"):
                    need(zf.read("exports/" + earlier + "/payload.json.gz") == decoded[earlier]["compressed"],
                         "Actual ZIP compressed export differs from log")
                    need(json.loads(zf.read("exports/" + earlier + "/envelope.json"))
                         == decoded[earlier]["envelope"], "Actual ZIP export envelope differs")
            artifact_reports[stage] = {"id": artifact["id"], "name": artifact["name"],
                                      "actual_zip": actual, "files": len(members),
                                      "all_member_bodies_independently_hashed": True,
                                      "export": export["envelope"],
                                      "native_parts": [{"path": n, **pin} for n, pin in members.items() if native_part(n)]}
            zip_data[stage] = (zf, members)
        result["artifacts"] = artifact_reports
        files = decoded["complete"]["files"]
        original_path = "prepared/source/original/CellOrdinary16381.lean"
        if original_path in files:
            need(binding(files[original_path]) == {k: PINS["request"]["inputs"][-1][k]
                 for k in ("bytes", "sha256", "git_blob")}, "Original row bytes differ")
        controls = {}
        for path, blob in PINS["request"]["control_blobs"].items():
            key = "provenance/" + path
            if key not in files:
                continue
            actual = binding(files[key])
            need(actual["git_blob"] == blob, "Executed control differs: " + path)
            controls[path] = actual
        result["authenticated_control_copies"] = controls
        request_raw = files.get("provenance/" + PINS["prefix"] + "/request.json",
                                files.get("setup/request.json"))
        need(request_raw is not None and binding(request_raw)["sha256"] == PINS["request_sha256"]
             and json.loads(request_raw) == PINS["request"], "Enabled exact request differs")
        for stage in ("prepare", "prove"):
            name = stage + "-result.json"
            if name in files:
                result[stage + "_receipt"] = json.loads(files[name])
        for stage in ("generation", "proof"):
            name = stage + "/commands.json"
            if name in files:
                result[stage + "_commands"] = command_streams(files, stage, json.loads(files[name]))
        if "setup/runtime-install.json" in files:
            result["runtime_install_receipt"] = json.loads(files["setup/runtime-install.json"])
            if result["runtime_install_receipt"]["status"] == "passed":
                result["runtime_evidence"] = check_runtime_report(files)
        if "proof/result.json" not in files:
            result["authentication_status"] = "passed"
            result["proof_outcome"] = "NO_COMPLETE_PROOF_RECEIPT"
            result["actual_failure"] = result.get("prove_receipt", result.get("prepare_receipt", result.get("runtime_install_receipt", {}))).get("failure")
            return 0
        proof = json.loads(files["proof/result.json"])
        result["proof_receipt"] = proof
        objects = proof.get("objects", [])
        _, members = zip_data["complete"]
        object_names = set()
        for item in objects:
            name = safe_path(item["path"])
            need(name not in object_names, "Duplicate native object report")
            object_names.add(name)
            actual = members.get("proof/project/" + name)
            need(actual == {k: item[k] for k in ("bytes", "sha256")}, "Native proof object body differs: " + name)
        result["native_object_report_bodies_authenticated"] = len(objects)
        result["additional_native_parts_independently_hashed"] = [
            {"path": n, **pin} for n, pin in members.items()
            if n.startswith("proof/project/") and native_part(n)
            and n.removeprefix("proof/project/") not in object_names]
        if proof["status"] != "passed":
            result["authentication_status"] = "passed"
            result["proof_outcome"] = "FAILED"
            result["actual_failure"] = proof.get("failure")
            result["actual_failed_commands"] = [c for c in result.get("proof_commands", []) if c["status"] != "passed"]
            return 0
        need(run["conclusion"] == job["conclusion"] == "success", "Successful proof inside a non-successful workflow requires separate review")
        prepare, prove = result["prepare_receipt"], result["prove_receipt"]
        need(prepare["status"] == "prepared" and prove["status"] == "proved"
             and prove["native_row_proved"] is True
             and prepare["head"] == prove["head"] == PINS["activation"]
             and prepare["source_commit"] == prove["source_commit"] == PINS["source_claim"]
             and prepare["contract_commit"] == prove["contract_commit"] == PINS["request"]["contract"]["commit"]
             and prepare["source_control_git_rechecks"] == prove["source_control_git_rechecks"] == "passed",
             "Missing successful source-bound producer stages")
        need(len(controls) == len(PINS["request"]["control_blobs"]), "Missing executed control snapshots")
        manifest_raw = files["proof/source-manifest.json"]
        need(manifest_raw == files["prepared/source-manifest.json"], "Prepared/proof source manifests differ")
        manifest = json.loads(manifest_raw)
        need(proof["source_manifest_sha256"] == prepare["source_manifest_sha256"] == binding(manifest_raw)["sha256"],
             "Proof source manifest SHA differs")
        segments = prepare["actual_segments"]
        need(type(segments) is int and 22 <= segments <= 32, "Wrong actual segment count")
        module = "lemmas.E1052SessionQx4d.Row682"
        expected_modules = [r["module"] for r in PINS["request"]["inputs"][:3]]
        expected_modules += [module + ".Cursors"] + [module + f".Segment{i:02}" for i in range(segments)] + [module + ".Final", "Row682Contract"]
        expected_targets = PINS["helper_axioms"] + [
            "E1052SessionQx4d.Row682." + n for n in
            ["initial", "cutoff_exact"] + [f"segment{i:02}" for i in range(segments)] +
            ["residual_closed", "position", "accepted", "closed"]]
        expected_targets += ["E1052SessionQx4d.Row682Review." + n
                             for n in ("position_exact", "accepted_exact", "closed_exact")]
        need(manifest["axiom_targets"] == expected_targets, "Exact named axiom targets differ")
        need([r["module"] for r in manifest["sources"]] == expected_modules,
             "Omitted or unexpected source module")
        for i, row in enumerate(PINS["request"]["inputs"][:3]):
            need(manifest["sources"][i] == {k: row[k] for k in ("path", "module", "bytes", "sha256", "git_blob")},
                 "Original dependency source binding differs")
        need(manifest["scope"] == "exact-original-row682-only"
             and manifest["claim_commit"] == PINS["source_claim"]
             and manifest["source_commit"] is None
             and manifest["generated_by_control_commit"] == PINS["activation"], "Changed scope/source provenance")
        verifier_data = files["proof/verify.py"]
        need(binding(verifier_data) == PINS["request"]["verifier"], "Proof verifier is not accepted607 exact bytes")
        verifier = {"__name__": "row682_reconciliation_pinned_verifier",
                    "__file__": str(output / "authenticated-complete/proof/verify.py")}
        exec(compile(verifier_data, "pinned-verify.py", "exec"), verifier)
        verifier["validate_manifest"](manifest)
        project = output / "authenticated-complete/proof/project"
        checked_sources = verifier["check_sources"](project, manifest)
        for key in ("sources_before", "sources_after", "snapshot_sources_after"):
            need(proof[key] == checked_sources, "Before/after source inventory differs: " + key)
        expected_native_roots = {n.replace(".", "/") for n in expected_modules} | {"VerificationAxiomAudit"}
        for name in expected_native_roots:
            need("proof/project/" + name + ".olean" in members, "Missing actual compiled object: " + name)
        for name in members:
            if name.startswith("proof/project/") and native_part(name):
                root_name = re.sub(r"(?:\.olean(?:\.[A-Za-z0-9_-]+)*|\.ilean|\.ir(?:\.[A-Za-z0-9_-]+)*)$", "", name.removeprefix("proof/project/"))
                need(root_name in expected_native_roots, "Unexpected native project module: " + name)
        for row in manifest["sources"] + manifest.get("inputs", []):
            need(files["prepared/source/" + row["path"]] == files["proof/project/" + row["path"]],
                 "A source changed between preparation and proof")
        contract = files["proof/project/Row682Contract.lean"]
        need(binding(contract) == {k: PINS["request"]["contract"][k] for k in ("bytes", "sha256", "git_blob")},
             "Original independent contract bytes differ")
        original = files[original_path].decode()
        final = files["proof/project/lemmas/E1052SessionQx4d/Row682/Final.lean"].decode()
        for name, exact in (("position", "position_exact"), ("accepted", "accepted_exact"), ("closed", "closed_exact")):
            need(literal_type(original, name) == literal_type(final, name) == literal_type(contract.decode(), exact),
                 "Original/candidate/independent literal types differ: " + name)
        cursors = json.loads(files["prepared/source/row682-cursors.json"])
        need(cursors["complete"] is True and cursors["cursors"][-1] == [[], 0]
             and len(cursors["cursors"]) == segments + 1 and cursors["actions"] == 704
             and cursors["chunk_fuel"] == 32, "Incomplete generated full cursor")
        helper = json.loads(files["prepare-result.json"])
        need(helper["expected_proof_commands"] == 2 * segments + 15
             and helper["source_modules"] == segments + 6
             and helper["axiom_reports_expected"] == segments + 23, "Wrong complete gate counts")
        commands = json.loads(files["proof/commands.json"])
        need(len(commands) == proof["commands_total"] == proof["commands_passed"] == 2 * segments + 15,
             "Incomplete proof command matrix")
        expected_labels = ["compiler-version"]
        for name in expected_modules:
            expected_labels += ["compile-" + name, "kernel-" + name]
        expected_labels += ["compile-axiom-audit", "kernel-axiom-audit"]
        need([c["label"] for c in commands] == expected_labels, "Wrong command order")
        sdk = proof["toolchain_root"]
        strict = [sdk + "/bin/lean", "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        need(commands[0]["argv"] == [sdk + "/bin/lean", "--version"], "Wrong compiler version command")
        need(files["proof/" + commands[0]["stdout"]["path"]].decode().strip() == proof["compiler_version"]
             and files["proof/" + commands[0]["stderr"]["path"]] == b"", "Compiler version stream differs")
        entrypoint = prove["canonical_entrypoint"]
        argv = entrypoint["sys_argv"]
        expected_cwd = argv[argv.index("--output") + 1] + "/project"
        need(proof["source_root"] != expected_cwd, "Proof reused the generation project")
        for command in commands:
            need(command["cwd"] == expected_cwd and command["environment"]["LEAN_PATH"] == expected_cwd,
                 "Command did not execute in the fresh isolated proof project")
        need("version 4.33.1," in proof["compiler_version"]
             and PINS["compiler_commit"] in proof["compiler_version"], "Wrong observed compiler")
        for i, row in enumerate(manifest["sources"]):
            comp, kernel = commands[1+2*i:3+2*i]
            need(comp["argv"] == strict + ["-o", str(PurePosixPath(row["path"]).with_suffix(".olean")), row["path"]],
                 "Changed strict compile command")
            need(kernel["argv"] == [sdk + "/bin/leanchecker", "--verbose", row["module"]], "Changed kernel command")
            need(files["proof/" + comp["stdout"]["path"]] == files["proof/" + comp["stderr"]["path"]] == b"",
                 "Successful ordinary compile emitted diagnostics")
            need(("replaying " + row["module"]).encode() in files["proof/" + kernel["stdout"]["path"]]
                 and files["proof/" + kernel["stderr"]["path"]] == b"", "Missing clean kernel replay")
        for c in commands:
            need(c["status"] == "passed" and c["exit_code"] == 0 and c["failure_reason"] is None
                 and c["rss_limit_mib"] == 3500 and c["peak_sampled_group_rss_bytes"] <= 3500*1024*1024
                 and c["timeout_seconds"] == (30 if c["index"] == 0 else 300), "Invalid successful command receipt")
        axcomp, axkernel = commands[-2:]
        need(axcomp["argv"] == strict + ["-o", "VerificationAxiomAudit.olean", "VerificationAxiomAudit.lean"]
             and axkernel["argv"] == [sdk + "/bin/leanchecker", "--verbose", "VerificationAxiomAudit"],
             "Wrong independent axiom audit commands")
        audit = files["proof/project/VerificationAxiomAudit.lean"]
        expected_audit = "".join("import " + row["module"] + "\n" for row in manifest["sources"])
        expected_audit += "\n" + "".join("#print axioms " + name + "\n" for name in manifest["axiom_targets"])
        need(audit == expected_audit.encode(), "Axiom audit source differs")
        axioms = verifier["parse_axioms"](files["proof/" + axcomp["stdout"]["path"]].decode(), manifest["axiom_targets"])
        need(axioms == proof["axiom_reports"] and len(axioms) == segments + 23, "Axiom report matrix differs")
        need(files["proof/" + axcomp["stderr"]["path"]] == b""
             and files["proof/" + axkernel["stderr"]["path"]] == b""
             and b"replaying VerificationAxiomAudit" in files["proof/" + axkernel["stdout"]["path"]],
             "Axiom audit replay is not clean")
        need(proof["runtime_before"]["status"] == proof["runtime_after"]["status"] == "passed"
             and proof["stock_checker_verdict"] is None, "Runtime rechecks or stock boundary differ")
        result.update(authentication_status="passed", proof_outcome="PROVED_EXACT_ROW_682",
                      native_row_verified=True, actual_segments=segments,
                      source_modules=segments+6, proof_commands=len(commands),
                      named_axiom_reports=len(axioms),
                      literal_original_contracts="all_three_exact",
                      kernel_mode="each_target_module_separately_not_fresh_transitive",
                      runtime_binary_bodies_independently_hashed_by_collector=False)
        return 0
    except BaseException as exc:
        result.update(authentication_status="failed", native_row_verified=False,
                      failure={"type": type(exc).__name__, "message": str(exc)})
        return 1
    finally:
        for zf in opened:
            zf.close()
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save(output / "reconciliation.json", result)
        print(json.dumps({k: result.get(k) for k in (
            "authentication_status", "proof_outcome", "native_row_verified", "actual_segments", "failure")}), flush=True)

if __name__ == "__main__":
    raise SystemExit(main())
