#!/usr/bin/env python3
"""Generate and verify only the exact owned original H3 rows 703, 704 or 705.

Full-state trace generation is untrusted. Literal segment proofs retain the
original decoder, including implicit zero-code tail actions, and end only at
the actual cursor([],0). Canonical proof acceptance uses the unchanged runner.
"""
from __future__ import annotations
import time

PROCESS_STARTED = time.monotonic()

import argparse
import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
from datetime import datetime, timezone
from urllib.parse import quote
from urllib.request import Request, build_opener, HTTPRedirectHandler

SESSION = "sess-20261214-0603-7a76"
CLAIM = "fa6d47d0b10be51f8057bf99f62a86647745c670"
BOOTSTRAP_SHA = "fd857fbeaa40e37bc6b0c49f944a0dde7146748cea9bf1dc55aa69c27b883c66"
RUNNER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
RUNTIME_SHA = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
CONTROL_PINS = {
    "source-origins.json": "3fa4101673c156321abe14b3a00d62c479bc47f298b2e51bde5638808c0ddfc4",
    "row-specs.json": "4fc49de00c660004eb2f864a95466be1892f0ef8947e1028f6eb11d69c0e8412",
    "GenerateRow.lean.in": "19e90e1820955f2e0b4ad37b855f70ef89f56e568a327ee1ce8df7d4ab7fded2",
    "generate_modules.py": "81a75e7e8b41c1ca14b497852031862403d5a109d7c48d168bd1f1a3cee67d3c"
}
CONTRACT_PINS = {
    703: "5bfa16f5d1759807117f15e17bdc6e0ca90181ee8106aed9dbd96104003c0663",
    704: "0e5a6e15cf8c8cbe866ce170a2fea1854ec989ce7297e03013c7e53332ed65bf",
    705: "6b3797ea55e6b7351a5dba3219f119307d7b9f2f686d458f90db9361a9c47838",
}
DEPENDENCIES = ["PureNumericDefault.lean", "lemmas/H3ResidualF2f3/Composition.lean",
                "lemmas/H3SegmentedF2f3/Adapter.lean"]


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("Immutable source retrieval must not redirect credentials")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def read_bound(path, expected):
    data = path.read_bytes()
    require(sha(data) == expected, "Binding mismatch: " + str(path))
    return data


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def source_binding(path, root):
    data = path.read_bytes()
    return {"path": str(path.relative_to(root)), "bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def fetch_input(entry, project):
    repo = entry["repository"]
    require(repo == "tharunekam/math-work", "Unexpected source repository")
    url = ("https://api.github.com/repos/" + repo + "/contents/" +
           quote(entry["path"], safe="/") + "?ref=" + quote(entry["commit"], safe=""))
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "rows703-704-705-hosted-7a76"}
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    with build_opener(NoRedirect).open(Request(url, headers=headers), timeout=30) as response:
        value = json.load(response)
    require(value.get("sha") == entry["git_blob"] and value.get("encoding") == "base64",
            "Wrong source response: " + entry["path"])
    data = base64.b64decode("".join(value["content"].split()), validate=True)
    require(sha(data) == entry["sha256"], "Source SHA-256 mismatch: " + entry["path"])
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    require(blob == entry["git_blob"], "Source Git blob mismatch: " + entry["path"])
    local = Path(entry["local_path"])
    require(not local.is_absolute() and ".." not in local.parts, "Unsafe source path")
    target = project / local
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_bytes(data)
    return {"origin": entry, "materialized": source_binding(target, project)}


def prepare_generation(controls, project, all_specs, row):
    require(all_specs["session_id"] == SESSION and all_specs["claim_commit"] == CLAIM,
            "Wrong frozen generation specification")
    require(all_specs["segment_fuel_bound"] == 16 and all_specs["generation_action_cap"] == 4096 and
            all_specs["initial_depth"] == 55 and
            all_specs["initial_state"] == {"lower": 2048, "tags": [31, 223, 607], "ratio": [1, 1]},
            "Changed original initial state or resource policy")
    matches = [item for item in all_specs["rows"] if item["row"] == row]
    require(len(matches) == 1, "Missing or duplicate row specification")
    spec = matches[0]
    original = (project / "original" / (spec["original_module"] + ".lean")).read_bytes()
    require(sha(original) == spec["original_source_sha256"], "Original source changed")
    literals = re.findall(r"0x[0-9a-f]+", original.decode())
    require(len(literals) == 2 and set(literals) == {spec["packed"]}, "Original certificate differs")
    original_manifest = json.loads((project / "original/remaining-manifest.json").read_text())
    require(len(original_manifest["rows"]) == 842, "Wrong original manifest")
    item = original_manifest["rows"][row]
    require((item["mode"], item["base"], item["original_index"], item["module"], item["certificate"]) ==
            (spec["mode"], spec["w"], spec["position"], spec["original_module"], spec["packed"]),
            "Original row-to-literal binding differs")
    require(spec["e"] == 53 and spec["namespace"] == f"E1052Session7a76.Row{row}" and
            spec["module"] == "lemmas." + spec["namespace"], "Wrong original search or owned namespace")
    source = read_bound(controls / "GenerateRow.lean.in", CONTROL_PINS["GenerateRow.lean.in"]).decode()
    replacements = {"ROW": row, "ORIGINAL_NAMESPACE": spec["original_namespace"], "PACKED": spec["packed"],
                    "W": spec["w"], "MODE": spec["mode"], "POSITION": spec["position"],
                    "ENCODED_ACTIONS": spec["encoded_actions"]}
    for key, value in replacements.items():
        require("@" + key + "@" in source, "Missing generator placeholder: " + key)
        source = source.replace("@" + key + "@", str(value))
    require(re.search(r"@[A-Z_]+@", source) is None, "Unfilled generator placeholder")
    (project / f"GenerateRow{row}.lean").write_text(source)
    (project / "generate_modules.py").write_bytes(
        read_bound(controls / "generate_modules.py", CONTROL_PINS["generate_modules.py"]))
    write_json(project / "row-spec.json", spec)
    return spec


def make_manifest(project, spec, trace, generated, control_commit):
    row, count = spec["row"], trace["segments"]
    prefix = f"lemmas/E1052Session7a76/Row{row}/"
    paths = [prefix + name + ".lean" for name in
             ["Cursors"] + [f"Segment{i:02}" for i in range(count)] + ["Final"]]
    require([entry["path"] for entry in generated["files"]] == paths, "Emitter source inventory differs")
    for entry in generated["files"]:
        require(entry == source_binding(project / entry["path"], project), "Emitter source bytes changed")
    paths = DEPENDENCIES + paths + [f"review/Row{row}Contract.lean"]
    entries = []
    for path in paths:
        entry = source_binding(project / path, project)
        entry["module"] = path[:-5].replace("/", ".")
        entries.append(entry)
    residual_names = ["residual_singleton", "child_splice", "decode_succ",
                      "advance_preserves_residual", "compose_segments", "decode_of_advance",
                      "decode_of_segment_and_residual", "run_of_residual", "run_of_advance",
                      "test_of_residual", "test_of_advance"]
    targets = ["H3ResidualF2f3." + name for name in residual_names]
    targets += ["H3SegmentedF2f3." + name for name in
                ["cachedAdvance_eq", "checkSegment_sound", "checkSegment_preserves_residual"]]
    namespace = spec["namespace"]
    targets += [namespace + "." + name for name in
                ["initial", "cutoff_exact"] + [f"segment{i:02}" for i in range(count)] +
                ["residual_closed", "position", "accepted", "closed"]]
    targets += [namespace + "Review." + name for name in
                ["position_exact", "accepted_exact", "closed_exact"]]
    require(len(entries) == count + 6 and len(targets) == count + 23 and
            len(set(targets)) == len(targets), "Incomplete canonical inventory")
    return {"schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
            "scope": f"Original row{row} only: {spec['mode']} mode, base{spec['w']}, position{spec['position']}, exact original position/accepted/closed triple. Full original terminal cursor, including implicit zero-code tails. No whole-H3, stock, PR or merge verdict.",
            "source_commit": None, "generation_control_commit": control_commit,
            "source_commit_note": "Generated source bytes are pinned by this manifest; they were not preexisting proof files in the control commit.",
            "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
            "contract_module": f"review.Row{row}Contract", "sources": entries,
            "inputs": [source_binding(project / "original" / (spec["original_module"] + ".lean"), project),
                       source_binding(project / "original/remaining-manifest.json", project)],
            "axiom_targets": targets}


def ensure_budget(deadline, result, stage):
    remaining = deadline - time.monotonic()
    if remaining <= 0:
        result["outer_timeout"] = True
        result["outer_timeout_stage"] = stage
        raise TimeoutError("Whole reconstruction budget exhausted before " + stage)
    return remaining


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--row", required=True, type=int, choices=[703, 704, 705])
    parser.add_argument("--outer-seconds", required=True, type=float)
    parser.add_argument("--toolchain", required=True, type=Path)
    parser.add_argument("--runtime-manifest", required=True, type=Path)
    parser.add_argument("--runner", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    require(0 < args.outer_seconds <= 7200, "Outer budget must be finite, positive and at most 7200 seconds")
    deadline = PROCESS_STARTED + args.outer_seconds
    row = args.row
    controls = Path(__file__).resolve().parent
    output = args.output.resolve()
    require(not output.exists(), "Output already exists; refusing to overwrite evidence")
    output.mkdir(parents=True)
    project = output / "generated-source"
    project.mkdir()
    generation = output / "generation-evidence"
    generation.mkdir()
    result = {"schema_version": 1, "status": "failed", "session_id": SESSION, "row": row,
              "run_kind": "NEW_HOSTED_GENERATION", "claim_commit": CLAIM,
              "outer_reconstruction_seconds": args.outer_seconds,
              "outer_deadline_from_module_start": True,
              "started_utc": datetime.now(timezone.utc).isoformat(),
              "stock_checker_verdict": None, "upstream_publication": None,
              "resource_limits": {"memory_mib": 3500, "compile_seconds": 300, "kernel_seconds": 300,
                                  "segment_fuel_bound": 16, "generation_action_cap": 4096}}
    runner = None
    bootstrap = None
    canonical_process = None
    observed = set()
    write_json(output / "reconstruction-result.json", result)
    try:
        ensure_budget(deadline, result, "initialization")
        control_copy = output / "controls"
        control_copy.mkdir()
        for name, expected in CONTROL_PINS.items():
            (control_copy / name).write_bytes(read_bound(controls / name, expected))
        contract_name = f"Row{row}Contract.lean"
        contract = read_bound(controls / contract_name, CONTRACT_PINS[row])
        (control_copy / contract_name).write_bytes(contract)
        bootstrap_data = read_bound(controls / "runtime_bootstrap.py", BOOTSTRAP_SHA)
        (control_copy / "runtime_bootstrap.py").write_bytes(bootstrap_data)
        bootstrap_spec = importlib.util.spec_from_file_location("shared_runtime_bootstrap", controls / "runtime_bootstrap.py")
        bootstrap = importlib.util.module_from_spec(bootstrap_spec)
        bootstrap_spec.loader.exec_module(bootstrap)
        origins = json.loads((control_copy / "source-origins.json").read_text())
        require(origins["session_id"] == SESSION and origins["claim_commit"] == CLAIM, "Wrong input ownership")
        runtime_bytes = read_bound(args.runtime_manifest, RUNTIME_SHA)
        read_bound(args.runner, RUNNER_SHA)
        shutil.copyfile(Path(__file__), output / "reconstruct.py")
        result["control_sha256"] = sha(Path(__file__).read_bytes())
        runner_spec = importlib.util.spec_from_file_location("exact_canonical_runner", args.runner)
        runner = importlib.util.module_from_spec(runner_spec)
        runner_spec.loader.exec_module(runner)
        toolchain = args.toolchain.resolve(strict=True)
        result["runtime_before"] = runner.check_runtime(toolchain, json.loads(runtime_bytes))
        selected = [entry for entry in origins["entries"] if row in entry["rows"]]
        require(len(selected) == 7, "Incomplete fixed input inventory")
        result["materialized_inputs"] = [fetch_input(entry, project) for entry in selected]
        contract_path = project / "review" / contract_name
        contract_path.parent.mkdir()
        contract_path.write_bytes(contract)
        spec = prepare_generation(controls, project, json.loads((control_copy / "row-specs.json").read_text()), row)
        result["original_identity"] = spec
        environment = {"PATH": str(toolchain / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(project),
                       "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(output / "tmp")}
        (output / "tmp").mkdir()
        recorder = runner.Recorder(generation, project, environment, 3500)
        strict = [str(toolchain / "bin/lean"), "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        for path in DEPENDENCIES:
            ensure_budget(deadline, result, "generation-input-" + Path(path).stem)
            recorder.run("generation-input-" + Path(path).stem,
                         strict + ["-o", str(Path(path).with_suffix(".olean")), path], 300)
        ensure_budget(deadline, result, "untrusted-full-cursor-generation")
        recorder.run("untrusted-full-cursor-generation",
                     strict + ["--run", f"GenerateRow{row}.lean"], 300)
        ensure_budget(deadline, result, "literal-proof-emitter")
        recorder.run("literal-proof-emitter", [sys.executable, "-I", str(project / "generate_modules.py")], 300)
        emitter_spec = importlib.util.spec_from_file_location("pinned_full_cursor_emitter", project / "generate_modules.py")
        emitter = importlib.util.module_from_spec(emitter_spec)
        emitter_spec.loader.exec_module(emitter)
        trace_data = json.loads((project / f"row{row}-cursors.json").read_text())
        trace = emitter.validate_trace(spec, trace_data)
        generated = json.loads((project / f"row{row}-generated-manifest.json").read_text())
        for key, value in trace.items():
            require(generated[key] == value, "Generated manifest trace mismatch: " + key)
        manifest = make_manifest(project, spec, trace, generated, os.environ.get("GITHUB_SHA"))
        runner.validate_manifest(manifest)
        runner.check_sources(project, manifest)
        manifest_path = output / "canonical-source-manifest.json"
        write_json(manifest_path, manifest)
        manifest_sha = sha(manifest_path.read_bytes())
        count = trace["segments"]
        commands = 2 * count + 15
        result.update({"actual_actions": trace["actual_actions"], "encoded_actions": trace["encoded_actions"],
                       "zero_code_tail_actions": trace["zero_code_tail_actions"], "segments": count,
                       "segment_fuels": trace["segment_fuels"], "terminal": trace["terminal"],
                       "canonical_modules": len(manifest["sources"]),
                       "canonical_axiom_targets": len(manifest["axiom_targets"]), "canonical_commands": commands,
                       "canonical_manifest_sha256": manifest_sha,
                       "generated_manifest_sha256": sha((project / f"row{row}-generated-manifest.json").read_bytes()),
                       "trace_sha256": sha((project / f"row{row}-cursors.json").read_bytes()),
                       "canonical_source_bytes": sum(entry["bytes"] for entry in manifest["sources"])})
        canonical_output = output / "canonical"
        argv = [sys.executable, str(args.runner.resolve()), "--source-root", str(project),
                "--manifest", str(manifest_path), "--manifest-sha256", manifest_sha,
                "--toolchain", str(toolchain), "--runtime-manifest", str(args.runtime_manifest.resolve()),
                "--runtime-manifest-sha256", RUNTIME_SHA, "--output", str(canonical_output),
                "--memory-mib", "3500", "--compile-seconds", "300", "--kernel-seconds", "300"]
        result["canonical_argv"] = argv
        write_json(output / "reconstruction-result.json", result)
        stdout_path = output / "canonical-wrapper.stdout"
        stderr_path = output / "canonical-wrapper.stderr"
        result["outer_canonical_wall_seconds"] = ensure_budget(deadline, result, "canonical-launch")
        write_json(output / "reconstruction-result.json", result)
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            canonical_process = subprocess.Popen(argv, cwd=output, env=environment,
                stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr, start_new_session=True)
            while True:
                observed = bootstrap.descendants(observed | {canonical_process.pid})
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    result["outer_timeout"] = True
                    result["outer_timeout_stage"] = "canonical"
                    result["descendant_cleanup"] = bootstrap.terminate_tree(canonical_process, observed)
                    result["canonical_exit_code"] = canonical_process.returncode
                    raise RuntimeError("Whole reconstruction timeout during canonical verification; per-command 300s limits unchanged")
                try:
                    canonical_code = canonical_process.wait(timeout=min(20, remaining))
                    break
                except subprocess.TimeoutExpired:
                    commands_path = canonical_output / "commands.json"
                    if commands_path.exists():
                        try:
                            current = json.loads(commands_path.read_text())
                            print("Row", row, "canonical commands", len(current), "latest",
                                  current[-1]["label"], current[-1]["status"], flush=True)
                        except (ValueError, KeyError, IndexError):
                            pass
        result["canonical_exit_code"] = canonical_code
        require(canonical_code == 0, "Canonical gate failed")
        final_receipt = json.loads((canonical_output / "result.json").read_text())
        require(final_receipt["status"] == "passed" and
                final_receipt["commands_passed"] == final_receipt["commands_total"] == commands and
                [item["declaration"] for item in final_receipt["axiom_reports"]] == manifest["axiom_targets"],
                "Incomplete canonical command or named-theorem coverage")
        require(all(set(item["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"}
                    for item in final_receipt["axiom_reports"]), "Unapproved canonical axiom")
        require(final_receipt["source_manifest_sha256"] == manifest_sha and
                final_receipt["runner_sha256"] == RUNNER_SHA and
                final_receipt["runtime_manifest_sha256"] == RUNTIME_SHA and
                final_receipt["scope"] == manifest["scope"] and final_receipt.get("finished_utc"),
                "Canonical receipt identities differ or result is incomplete")
        require(final_receipt["memory_mib"] == 3500 and
                final_receipt["compile_seconds"] == final_receipt["kernel_seconds"] == 300,
                "Canonical resource caps changed")
        require(final_receipt["stock_checker_verdict"] is None and
                final_receipt["upstream_publication"] is None, "Out-of-scope canonical verdict")
        result["canonical_receipt_sha256"] = sha((canonical_output / "result.json").read_bytes())
        require(sha(Path(__file__).read_bytes()) == result["control_sha256"], "Controller changed")
        for name, expected in CONTROL_PINS.items():
            read_bound(controls / name, expected)
        read_bound(controls / contract_name, CONTRACT_PINS[row])
        read_bound(args.runtime_manifest, RUNTIME_SHA)
        read_bound(args.runner, RUNNER_SHA)
        read_bound(controls / "runtime_bootstrap.py", BOOTSTRAP_SHA)
        ensure_budget(deadline, result, "acceptance")
        result["status"] = "passed"
    except BaseException as exc:
        result["status"] = "failed"
        result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
        if canonical_process is not None and bootstrap is not None and "descendant_cleanup" not in result:
            if canonical_process.poll() is None or observed:
                result["descendant_cleanup"] = bootstrap.terminate_tree(canonical_process, observed)
                result["canonical_exit_code"] = canonical_process.returncode
        if result.get("descendant_cleanup", {}).get("running_survivors"):
            result["unsafe_to_continue"] = True
    finally:
        for name in ["canonical-wrapper.stdout", "canonical-wrapper.stderr"]:
            path = output / name
            if path.exists():
                result[name] = source_binding(path, output)
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        write_json(output / "reconstruction-result.json", result)
        if runner is not None:
            runner.write_evidence_index(output)
        print(json.dumps({"status": result["status"], "row": row,
                          "receipt": str(output / "reconstruction-result.json"),
                          "failure": result.get("failure")}), flush=True)
    return 0 if result["status"] == "passed" else 1


def interrupted(signum, _frame):
    raise InterruptedError(f"Received signal {signum}")


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    sys.exit(main())
