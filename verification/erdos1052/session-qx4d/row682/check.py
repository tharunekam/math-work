"""Prepare and independently verify only the unchanged original E1052 packet row682."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys

sys.dont_write_bytecode = True

SESSION = "sess-20261214-0559-qx4d"
CLAIM = "7168ca0b692014490ba727e20b6c112b398f6fb8"
ORIGINAL = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
CONTRACT_COMMIT = "844b270e0d825cfff94f09a57b7a5082279b719a"
CONTRACT_PATH = "verification/erdos1052/session-qx4d/row682/independent-contract/Row682Contract.lean"
CONTRACT_BINDING = {"bytes": 1734, "git_blob": "cc08b953f96a8ae7f25a636bc5e2842ba4a4d6ad",
                    "sha256": "046005ff118cd8a418549ea67114f35bca773ca2ecfac79f47279b3624e37076"}
VERIFIER_BINDING = {"bytes": 26176, "git_blob": "c9f4217694fffe739d449530ba513a704cc8c6be",
                    "sha256": "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"}
PREFIX = "verification/erdos1052/session-qx4d/row682"
WORKFLOW = ".github/workflows/e1052-row682-qx4d.yml"
NAMESPACE = "E1052SessionQx4d.Row682"
MODULE = "lemmas.E1052SessionQx4d.Row682"
ORIGINAL_SOURCE_SHA = "30b92412c6c316a90f1315187363d8dda973662b66318bdcc428074ff52251fe"
FIXED_INPUTS = [
    {"repository_path": "lemmas/E1052H3Ced9/remaining/PureNumericDefault.lean",
     "path": "PureNumericDefault.lean", "module": "PureNumericDefault",
     "bytes": 350975, "git_blob": "900aa63f3c5c4f730f6bd0cf57e7bcab624fd965",
     "sha256": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"},
    {"repository_path": "lemmas/H3ResidualF2f3/Composition.lean",
     "path": "lemmas/H3ResidualF2f3/Composition.lean",
     "module": "lemmas.H3ResidualF2f3.Composition",
     "bytes": 10183, "git_blob": "99f5e92b51879b5abea45d88790fe29eb2442891",
     "sha256": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b"},
    {"repository_path": "lemmas/H3SegmentedF2f3/Adapter.lean",
     "path": "lemmas/H3SegmentedF2f3/Adapter.lean",
     "module": "lemmas.H3SegmentedF2f3.Adapter",
     "bytes": 3935, "git_blob": "e39ffdc48eb1df5529125e4c224eaedcd7fee6df",
     "sha256": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f"},
    {"repository_path": "lemmas/E1052H3Ced9/remaining/CellOrdinary16381.lean",
     "path": "original/CellOrdinary16381.lean", "bytes": 1104,
     "git_blob": "2ed16c11d86d6d6350a059144aa5463797b87e40",
     "sha256": ORIGINAL_SOURCE_SHA},
]
HELPER_AXIOMS = [
    "H3ResidualF2f3.residual_singleton", "H3ResidualF2f3.child_splice",
    "H3ResidualF2f3.decode_succ", "H3ResidualF2f3.advance_preserves_residual",
    "H3ResidualF2f3.compose_segments", "H3ResidualF2f3.decode_of_advance",
    "H3ResidualF2f3.decode_of_segment_and_residual", "H3ResidualF2f3.run_of_residual",
    "H3ResidualF2f3.run_of_advance", "H3ResidualF2f3.test_of_residual",
    "H3ResidualF2f3.test_of_advance", "H3SegmentedF2f3.cachedAdvance_eq",
    "H3SegmentedF2f3.checkSegment_sound", "H3SegmentedF2f3.checkSegment_preserves_residual",
]

def need(value, message):
    if not value:
        raise RuntimeError(message)

def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args]).decode().strip()

def manifest_entry(source, path, module=None):
    row = {"path": path, **binding((source / path).read_bytes())}
    if module is not None:
        row["module"] = module
    return row

def load_harness(path):
    spec = importlib.util.spec_from_file_location("row682_pinned_verify", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("phase", choices=("prepare", "prove"))
    for name in ("controls", "source", "contract-source", "runtime", "output"):
        cli.add_argument("--" + name, required=True, type=Path)
    args = cli.parse_args()
    controls, source, contract_source, sdk, output = (
        getattr(args, name).resolve()
        for name in ("controls", "source", "contract_source", "runtime", "output"))
    output.mkdir(parents=True, exist_ok=True)
    control = controls / PREFIX
    result = {"schema": "e1052-row682-segmented-stage-v1", "phase": args.phase,
              "status": "failed", "session": SESSION, "packet": 682,
              "original_position": 504, "mode": "ordinary", "width": 16381, "exponent": 53,
              "native_row_proved": False, "official_stock_accepted": False,
              "root_problem_proved": False, "publication_performed": False,
              "started_utc": datetime.now(timezone.utc).isoformat()}
    harness = None
    try:
        request_path = control / "request.json"
        request = json.loads(request_path.read_bytes())
        need(request["schema"] == "e1052-row682-source-segmented-v1"
             and request["enabled"] is True and request["session"] == SESSION,
             "Wrong or disabled request")
        need(request["source_commit"] == CLAIM and request["original_source_commit"] == ORIGINAL,
             "Changed immutable source inputs")
        need(request["inputs"] == FIXED_INPUTS, "Changed original source/helper contracts")
        need(request["contract"] == {"commit": CONTRACT_COMMIT, "path": CONTRACT_PATH, **CONTRACT_BINDING},
             "Changed independent literal contract")
        need(request["verifier"] == VERIFIER_BINDING, "Changed accepted verifier")
        need(request["resources"] == {"memory_mib": 3500, "command_seconds": 300,
                                     "compiler_threads": 1, "segment_fuel": 32, "maximum_segments": 32,
                                     "encoded_actions": 704},
             "Changed fixed resource/segmentation limits")
        head = git(controls, "rev-parse", "HEAD")
        need(head == os.environ.get("GITHUB_SHA"), "Controls are not the executing run commit")
        need(git(source, "rev-parse", "HEAD") == CLAIM, "Wrong source checkout")
        need(git(contract_source, "rev-parse", "HEAD") == CONTRACT_COMMIT, "Wrong contract checkout")
        need(not git(controls, "status", "--porcelain") and not git(source, "status", "--porcelain")
             and not git(contract_source, "status", "--porcelain"),
             "Source/control checkout is dirty")
        expected_paths = {PREFIX + "/" + name for name in (
            "check.py", "setup_runtime.py", "verify.py", "generation/GenerateRow682.lean",
            "generation/generate_modules.py", "export.py")} | {WORKFLOW}
        need(set(request["control_blobs"]) == expected_paths, "Wrong executing control inventory")
        control_pins = {}
        for rel in sorted(expected_paths | {PREFIX + "/request.json"}):
            data = (controls / rel).read_bytes()
            need(subprocess.check_output(["git", "-C", str(controls), "show", "HEAD:" + rel]) == data,
                 "Uncommitted control: " + rel)
            if rel != PREFIX + "/request.json":
                need(binding(data)["git_blob"] == request["control_blobs"][rel], "Control blob differs: " + rel)
            path = output / "provenance" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
            control_pins[rel] = binding(data)
        need(binding((control / "verify.py").read_bytes()) == VERIFIER_BINDING,
             "Accepted row607 verifier bytes differ")
        contract_data = (contract_source / CONTRACT_PATH).read_bytes()
        need(binding(contract_data) == CONTRACT_BINDING, "Independent contract bytes differ")
        need(subprocess.check_output(["git", "-C", str(contract_source), "show",
                                      "HEAD:" + CONTRACT_PATH]) == contract_data,
             "Uncommitted independent contract")
        preserved_contract = output / "provenance" / "independent" / "Row682Contract.lean"
        preserved_contract.parent.mkdir(parents=True, exist_ok=True)
        preserved_contract.write_bytes(contract_data)
        result.update(head=head, source_commit=CLAIM, original_source_commit=ORIGINAL,
                      contract_commit=CONTRACT_COMMIT, contract_binding=CONTRACT_BINDING,
                      controls=control_pins, run_id=os.environ.get("GITHUB_RUN_ID"),
                      run_attempt=os.environ.get("GITHUB_RUN_ATTEMPT"))
        for row in FIXED_INPUTS:
            data = (source / row["repository_path"]).read_bytes()
            need(binding(data) == {key: row[key] for key in ("bytes", "sha256", "git_blob")},
                 "Original input differs: " + row["repository_path"])
            need(subprocess.check_output(["git", "-C", str(source), "show",
                                          "HEAD:" + row["repository_path"]]) == data,
                 "Uncommitted original input")
        harness = load_harness(control / "verify.py")
        runtime_path = sdk / "runtime-manifest.json"
        runtime_data = runtime_path.read_bytes()
        runtime_sha = hashlib.sha256(runtime_data).hexdigest()
        runtime = json.loads(runtime_data)
        result["runtime"] = harness.check_runtime(sdk, runtime)
        result["runtime_manifest_sha256"] = runtime_sha
        prepared = output / "prepared"
        project = prepared / "source"
        if args.phase == "prepare":
            need(not prepared.exists(), "Preparation directory is not fresh")
            project.mkdir(parents=True)
            generation = output / "generation"
            generation.mkdir()
            (generation / "tmp").mkdir()
            for row in FIXED_INPUTS:
                target = project / row["path"]
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes((source / row["repository_path"]).read_bytes())
            for original, staged in (
                ("generation/GenerateRow682.lean", "GenerateRow682.lean"),
                ("generation/generate_modules.py", "generate_modules.py"),
            ):
                path = project / staged
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes((control / original).read_bytes())
            (project / "Row682Contract.lean").write_bytes(contract_data)
            environment = {"PATH": str(sdk / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(project),
                           "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                           "TMPDIR": str(generation / "tmp"), "LEAN_NUM_THREADS": "1",
                           "MALLOC_ARENA_MAX": "1"}
            recorder = harness.Recorder(generation, project, environment, 3500)
            strict = [str(sdk / "bin/lean"), "--trust=0", "-j1", "-DElab.async=false",
                      "-DwarningAsError=true", "-M3500"]
            for row in FIXED_INPUTS[:3]:
                argv = strict + ["-o", str(Path(row["path"]).with_suffix(".olean")), row["path"]]
                record = recorder.run("prepare-" + row["module"], argv, 300)
                need(not recorder.text(record, "stdout") and not recorder.text(record, "stderr"),
                     "Preparatory dependency emitted diagnostics")
            record = recorder.run("untrusted-full-cursor-generation",
                                  strict + ["--run", "GenerateRow682.lean"], 300)
            need(not recorder.text(record, "stderr"), "Generator emitted stderr")
            recorder.run("emit-literal-proof-obligations",
                         [sys.executable, "-I", str(project / "generate_modules.py")], 300)
            generated = json.loads((project / "row682-generated-manifest.json").read_bytes())
            cursors = json.loads((project / "row682-cursors.json").read_bytes())
            segments = generated["segments"]
            need(type(segments) is int and 22 <= segments <= 32, "Invalid generated segment count")
            need(cursors["complete"] is True and cursors["cursors"][-1] == [[], 0]
                 and len(cursors["cursors"]) == segments + 1
                 and generated["terminal_cursor"] == [[], 0], "Incomplete full cursor")
            need(generated["encoded_actions"] == cursors["actions"] == 704
                 and generated["segment_fuel"] == cursors["chunk_fuel"] == 32,
                 "Changed encoded instruction or fuel count")
            modules = ["Cursors"] + [f"Segment{i:02d}" for i in range(segments)] + ["Final"]
            rows = [{key: row[key] for key in ("path", "module", "bytes", "sha256", "git_blob")}
                    for row in FIXED_INPUTS[:3]]
            for name in modules:
                module = MODULE + "." + name
                path = module.replace(".", "/") + ".lean"
                rows.append(manifest_entry(project, path, module))
                need(rows[-1]["bytes"] <= 524288, "Generated source exceeds source-size cap")
            rows.append(manifest_entry(project, "Row682Contract.lean", "Row682Contract"))
            axioms = HELPER_AXIOMS + [NAMESPACE + "." + name for name in (
                ["initial", "cutoff_exact"] + [f"segment{i:02d}" for i in range(segments)]
                + ["residual_closed", "position", "accepted", "closed"])]
            axioms += ["E1052SessionQx4d.Row682Review." + name
                       for name in ("position_exact", "accepted_exact", "closed_exact")]
            manifest = {"schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
                        "source_commit": None, "original_source_commit": ORIGINAL,
                        "generated_by_control_commit": head, "scope": "exact-original-row682-only",
                        "source_provenance": "Generated proof obligations are frozen below by exact bytes; they are not claimed to occur in the input commit.",
                        "contract_module": "Row682Contract", "sources": rows,
                        "inputs": [manifest_entry(project, "original/CellOrdinary16381.lean")],
                        "axiom_targets": axioms}
            need(len(rows) == segments + 6 and len(axioms) == segments + 23,
                 "Wrong complete source/audit inventory")
            harness.validate_manifest(manifest)
            harness.check_sources(project, manifest)
            save(prepared / "source-manifest.json", manifest)
            save(prepared / "runtime-manifest.json", runtime)
            result.update(status="prepared", source_modules=len(rows), axiom_reports_expected=len(axioms),
                          source_manifest_sha256=harness.file_digest(prepared / "source-manifest.json"),
                          encoded_digits=704, actual_segments=segments,
                          expected_proof_commands=2 * len(rows) + 3, generation_commands=recorder.commands,
                          proof_acceptance=False)
            harness.write_evidence_index(prepared)
        else:
            earlier = json.loads((output / "prepare-result.json").read_bytes())
            need(earlier["status"] == "prepared" and earlier["head"] == head
                 and earlier["controls"] == control_pins and not earlier["native_row_proved"],
                 "Prepared snapshot is not bound to the exact current controls")
            manifest_path = prepared / "source-manifest.json"
            need(harness.file_digest(manifest_path) == earlier["source_manifest_sha256"],
                 "Prepared source manifest changed")
            need(runtime_sha == earlier["runtime_manifest_sha256"], "Runtime manifest changed")
            argv = [str(control / "verify.py"), "--source-root", str(project),
                    "--manifest", str(manifest_path), "--manifest-sha256", earlier["source_manifest_sha256"],
                    "--toolchain", str(sdk), "--runtime-manifest", str(runtime_path),
                    "--runtime-manifest-sha256", runtime_sha, "--output", str(output / "proof"),
                    "--memory-mib", "3500", "--compile-seconds", "300", "--kernel-seconds", "300"]
            result["canonical_entrypoint"] = {"kind": "in-process Python call",
                "file": str(control / "verify.py"), "function": "main", "sys_argv": argv}
            save(output / "prove-result.json", result)
            previous = sys.argv
            try:
                sys.argv = argv
                code = harness.main()
            finally:
                sys.argv = previous
            receipt = json.loads((output / "proof/result.json").read_bytes())
            need(code == 0 and receipt["status"] == "passed"
                 and receipt["commands_total"] == receipt["commands_passed"] == earlier["expected_proof_commands"]
                 and len(receipt["axiom_reports"]) == earlier["axiom_reports_expected"], "Canonical row proof gate failed")
            result.update(status="proved", native_row_proved=True, source_modules=earlier["source_modules"],
                          actual_segments=earlier["actual_segments"],
                          commands_passed=receipt["commands_passed"], axiom_reports=len(receipt["axiom_reports"]),
                          proof_receipt=binding((output / "proof/result.json").read_bytes()))
        result["runtime_after"] = harness.check_runtime(sdk, runtime)
        need(git(controls, "rev-parse", "HEAD") == head
             and git(source, "rev-parse", "HEAD") == CLAIM
             and git(contract_source, "rev-parse", "HEAD") == CONTRACT_COMMIT,
             "A Git checkout head changed")
        need(not git(controls, "status", "--porcelain")
             and not git(source, "status", "--porcelain")
             and not git(contract_source, "status", "--porcelain"), "A checkout became dirty")
        for rel, expected in control_pins.items():
            need(binding((controls / rel).read_bytes()) == expected, "Control changed: " + rel)
        for row in FIXED_INPUTS:
            need(binding((source / row["repository_path"]).read_bytes())
                 == {key: row[key] for key in ("bytes", "sha256", "git_blob")},
                 "Original input changed: " + row["repository_path"])
        need(binding((contract_source / CONTRACT_PATH).read_bytes()) == CONTRACT_BINDING,
             "Independent contract changed")
        result["source_control_git_rechecks"] = "passed"
    except BaseException as exc:
        result["status"] = "failed"
        result["native_row_proved"] = False
        result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
    finally:
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        save(output / (args.phase + "-result.json"), result)
        index = []
        for path in sorted(output.rglob("*")):
            if path.is_file() and path != output / "SHA256SUMS":
                index.append(hashlib.sha256(path.read_bytes()).hexdigest()
                             + "  " + path.relative_to(output).as_posix() + "\n")
        (output / "SHA256SUMS").write_text("".join(index), encoding="utf-8")
        receipt_path = output / (args.phase + "-result.json")
        print("ROW682_STAGE_RECEIPT " + json.dumps({
            "phase": args.phase, "path": receipt_path.name, **binding(receipt_path.read_bytes()),
            "status": result["status"], "failure": result.get("failure")}), flush=True)
    return 0 if result["status"] in ("prepared", "proved") else 1

def interrupted(signum, _frame):
    raise InterruptedError("Received signal " + str(signum))

if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    raise SystemExit(main())
