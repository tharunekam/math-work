#!/usr/bin/env python3
"""Reconstruct and verify ONLY exact original row649 as a new hosted run.

The unavailable native attempt is not recovered or relabelled. Native
generation proposes data; exact full-state kernel checks prove every step.
This program reuses the reviewed canonical runner and its genuine runtime.
"""
from __future__ import annotations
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
import time
from datetime import datetime, timezone
from urllib.parse import quote
from urllib.request import Request, urlopen

SESSION = "sess-20261214-0603-7a76"
CLAIM = "084e604b6df703548e387a6c533425f8db8548c4"
ORIGINS_SHA = "7a139219fa8fe33c5226070a81a9a7c7a341831f63f9191b543b340ded6acca6"
CONTRACT_SHA = "a1d483bbdf7909971ebf833919ca9ceba11745ee255ef6ad836d75f6ab7a9177"
PRIOR_FAILURE_SHA = "bd8c9050b9fa8166a4edc3bd2808e08bb01be57693e62934f8532682f9149e33"
BOOTSTRAP_SHA = "fd857fbeaa40e37bc6b0c49f944a0dde7146748cea9bf1dc55aa69c27b883c66"
RUNNER_SHA = "d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044"
RUNTIME_SHA = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
PRE_OUTAGE_MANIFEST_SHA = "1541c3936f26267955d9c41107322f49a5fe14b04474cddaf412aad6c57cd2cb"
FAILED_SEGMENT_SHA = "eaed0bc34828392f9f5d25b6e5f6ef3af94c1c6ef81c2e7afc8fa540da5bf1f8"
PREFIX = "lemmas/E1052Session7a76/Row649/"
MODULE = "lemmas.E1052Session7a76.Row649"
NAMESPACE = "E1052Session7a76.Row649"
DEPENDENCIES = ["PureNumericDefault.lean", "lemmas/H3ResidualF2f3/Composition.lean",
                "lemmas/H3SegmentedF2f3/Adapter.lean"]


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
    url = ("https://api.github.com/repos/" + repo + "/contents/" +
           quote(entry["path"], safe="/") + "?ref=" + quote(entry["commit"], safe=""))
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "row649-hosted-7a76"}
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    with urlopen(Request(url, headers=headers), timeout=30) as response:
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


def transformed_templates(project):
    original = (project / "original/CellOrdinary21997.lean").read_text()
    packed = re.search(r"0x[0-9a-f]+", original).group(0)
    original_manifest = json.loads((project / "original/remaining-manifest.json").read_text())
    require(len(original_manifest["rows"]) == 842, "Wrong original row manifest")
    row = original_manifest["rows"][649]
    require((row["mode"], row["base"], row["original_index"], row["module"], row["certificate"]) ==
            ("ordinary", 21997, 734, "CellOrdinary21997", packed), "Wrong exact original row649 binding")
    emitter = (project / "templates/generate_modules.py").read_text()
    old_packed = re.search(r'^PACKED = "([^"]+)"', emitter, re.MULTILINE).group(1)
    generator = (project / "templates/GenerateRow607.lean").read_text().replace(old_packed, packed)
    for old, new in [
        ("SixHoles22621", "Ordinary21997"), ("Row607", "Row649"),
        ("row607", "row649"), ("row 607", "row 649"), ("packed607", "packed649"),
        ("22621", "21997"), ("sixHoles", "ordinary"),
        ("actionCount != 591", "actionCount != 637"), ("List.range 19", "List.range 20"),
        ("chunk < 18", "chunk < 19"), ('\\"row\\":607', '\\"row\\":649'),
        ('\\"position\\":66', '\\"position\\":734')]:
        generator = generator.replace(old, new)
    (project / "GenerateRow649.lean").write_text(generator)
    emitter = emitter.replace(old_packed, packed)
    for old, new in [
        ("Row607", "Row649"), ("row607", "row649"), ("row 607", "row 649"),
        ("SixHoles22621", "Ordinary21997"), ("sixHoles22621", "ordinary21997"),
        ("22621", "21997"), ("sixHoleRows", "ordinaryRows"), ("sixHoles", "ordinary"),
        ("position66", "position734"),
        ('607, 21997, 53, "ordinary", 66', '649, 21997, 53, "ordinary", 734'),
        ("== 591", "== 637"), ("min(32 * i, 591)", "min(32 * i, 637)"),
        ("len(cursors) == 20", "len(cursors) == 21"), ("i == 19", "i == 20"),
        ("range(19)", "range(20)"), ("ordinaryRows[66]", "ordinaryRows[734]"),
        ("ordinaryCells[66]", "ordinaryCells[734]"),
        ('"original_manifest_index": 607', '"original_manifest_index": 649'),
        ('"original_position": 66', '"original_position": 734'),
        ('"segments": 19', '"segments": 20'),
        ("52f152065646a4579d336f745b92b0f7b53c623f967ffddf6f69bf7472fa3f28",
         "400ddb81a4bda2ad95c4e615508edc40bb7fe6c9b63c8e5eafd41b5fb16c6a21")]:
        emitter = emitter.replace(old, new)
    (project / "generate_modules.py").write_text(emitter)
    require(int(packed, 16) % 128 == 55, "Wrong original cutoff exponent")


def midpoint_generator(project):
    text = """import lemmas.E1052Session7a76.Row649.Cursors

/-! Untrusted data only; both proposed transitions require kernel proofs. -/
open WitegForest H3ResidualF2f3 H3SegmentedF2f3 E1052Session7a76.Row649

def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"
def stateJson (s : State) : String :=
  "{\\"lower\\":" ++ toString s.lower ++ ",\\"tags\\":" ++ natListJson s.tags ++
  ",\\"ratio\\":[" ++ toString s.ratio.num ++ "," ++ toString s.ratio.den ++ "]}"
def itemJson (x : Item) : String :=
  "[" ++ toString x.1 ++ "," ++
  (match x.2 with | none => "null" | some s => stateJson s) ++ "]"
def cursorJson (c : Cursor) : String :=
  "[[" ++ String.intercalate "," (c.1.map itemJson) ++ "]," ++ toString c.2 ++ "]"
def main : IO Unit := do
  match cachedAdvance WitegSingleExceptions.filter 21997 53 .ordinary
      36028797018963968 16 cursor09.1 cursor09.2 with
  | none => throw <| IO.userError "Midpoint evaluation failed"
  | some middle =>
    IO.FS.writeFile "midpoint09.json" (cursorJson middle ++ "\\n")
    IO.println ("Generated untrusted midpoint with " ++ toString middle.1.length ++ " states")
"""
    (project / "GenerateMidpoint09.lean").write_text(text)


def emit_split(project):
    spec = importlib.util.spec_from_file_location("row649_literal_emitter", project / "generate_modules.py")
    emitter = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(emitter)
    data = json.loads((project / "row649-cursors.json").read_text())
    middle = json.loads((project / "midpoint09.json").read_text())
    require(data["row"] == 649 and data["w"] == 21997 and data["mode"] == "ordinary" and
            data["position"] == 734 and data["actions"] == 637 and len(data["cursors"]) == 21,
            "Wrong reconstructed trace")
    require(middle[1] == data["cursors"][9][1] // (9 ** 16), "Wrong midpoint remaining code")
    require(data["cursors"][10][1] == middle[1] // (9 ** 16), "Wrong midpoint successor code")
    literal = emitter.cursor(middle)  # Full fields; only literal data, not proof.
    directory = project / PREFIX
    credits = """/-!
Exact original row649 transition09 split after the recorded native failure.
Session sess-20261214-0603-7a76. New hosted reconstruction.
All original search, certificate and residual-interface credits are retained.
The full midpoint is untrusted data; both transitions use decide +kernel.
-/
"""
    (directory / "Midpoint09.lean").write_text(
        f"import {MODULE}.Cursors\n\n" + credits +
        f"\nnamespace {NAMESPACE}\n\nopen H3ResidualF2f3\n\n"
        f"def cursor09mid : Cursor :=\n  {literal}\n\nend {NAMESPACE}\n")
    for suffix, start, finish in [("A", "cursor09", "cursor09mid"), ("B", "cursor09mid", "cursor10")]:
        (directory / f"Segment09{suffix}.lean").write_text(
            f"import {MODULE}.Midpoint09\n\n" + credits +
            f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n"
            "set_option maxRecDepth 100000\nset_option maxHeartbeats 30000000\n\n"
            f"theorem segment09{suffix.lower()} :\n"
            "    checkSegment WitegSingleExceptions.filter 21997 53 .ordinary\n"
            f"      36028797018963968 16 {start} {finish} = true := by decide +kernel\n\n"
            f"end {NAMESPACE}\n")
    (directory / "Segment09.lean").write_text(
        f"import {MODULE}.Segment09A\nimport {MODULE}.Segment09B\n\n" + credits +
        f"\nnamespace {NAMESPACE}\n\nopen H3SegmentedF2f3\n\n"
        "theorem segment09 : rowResidual cursor09 = rowResidual cursor10 := by\n"
        "  calc\n"
        "    rowResidual cursor09 = rowResidual cursor09mid :=\n"
        "      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary\n"
        "        36028797018963968 16 cursor09 cursor09mid segment09a\n"
        "    _ = rowResidual cursor10 :=\n"
        "      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary\n"
        "        36028797018963968 16 cursor09mid cursor10 segment09b\n\n"
        f"end {NAMESPACE}\n")
    final = directory / "Final.lean"
    text = final.read_text()
    old = ("    _ = rowResidual cursor10 :=\n"
           "      checkSegment_preserves_residual WitegSingleExceptions.filter 21997 53 .ordinary\n"
           "        36028797018963968 32 cursor09 cursor10 segment09\n")
    require(text.count(old) == 1, "Expected exactly one original transition09 link")
    final.write_text(text.replace(old, "    _ = rowResidual cursor10 := segment09\n"))
    return {"midpoint_prefix_actions": 304, "midpoint_pending_states": len(middle[0]),
            "primitive_fuels": [32] * 9 + [16, 16] + [32] * 10,
            "last_segment_real_actions": 29, "last_segment_unused_fuel": 3}


def make_manifest(project, control_commit):
    names = ["Cursors"] + [f"Segment{i:02}" for i in range(9)]
    names += ["Midpoint09", "Segment09A", "Segment09B", "Segment09"]
    names += [f"Segment{i:02}" for i in range(10, 20)] + ["Final"]
    paths = DEPENDENCIES + [PREFIX + name + ".lean" for name in names] + ["review/Row649Contract.lean"]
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
    targets += [NAMESPACE + "." + name for name in
                ["initial", "cutoff_exact"] + [f"segment{i:02}" for i in range(20)] +
                ["segment09a", "segment09b", "residual_closed", "position", "accepted", "closed"]]
    targets += [NAMESPACE + "Review." + name for name in
                ["position_exact", "accepted_exact", "closed_exact"]]
    require(len(entries) == 29 and len(targets) == 45 and len(set(targets)) == 45,
            "Incomplete canonical proof or axiom inventory")
    return {"schema_version": 1, "session_id": SESSION, "claim_commit": CLAIM,
            "scope": "Original row649 only: ordinary mode, base21997, position734, exact original theorem triple. New hosted reconstruction, not recovery of a prior native archive. No whole-H3, stock, PR or merge verdict.",
            "source_commit": None, "generation_control_commit": control_commit,
            "source_commit_note": "Generated source bytes are bound by this manifest; they were not preexisting files in the control commit.",
            "original_source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
            "contract_module": "review.Row649Contract", "sources": entries,
            "inputs": [source_binding(project / "original/CellOrdinary21997.lean", project),
                       source_binding(project / "original/remaining-manifest.json", project)],
            "axiom_targets": targets}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchain", required=True, type=Path)
    parser.add_argument("--runtime-manifest", required=True, type=Path)
    parser.add_argument("--runner", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    controls = Path(__file__).resolve().parent
    output = args.output.resolve()
    require(not output.exists(), "Output already exists; refusing to overwrite evidence")
    output.mkdir(parents=True)
    project = output / "generated-source"
    project.mkdir()
    generation = output / "generation-evidence"
    generation.mkdir()
    result = {"schema_version": 1, "status": "failed", "session_id": SESSION, "row": 649,
              "run_kind": "NEW_HOSTED_RECONSTRUCTION", "prior_archive_recovered": False,
              "started_utc": datetime.now(timezone.utc).isoformat(), "stock_checker_verdict": None}
    runner = None
    bootstrap = None
    canonical_process = None
    observed = set()
    write_json(output / "reconstruction-result.json", result)
    try:
        read_bound(controls / "runtime_bootstrap.py", BOOTSTRAP_SHA)
        bootstrap_spec = importlib.util.spec_from_file_location("shared_runtime_bootstrap", controls / "runtime_bootstrap.py")
        bootstrap = importlib.util.module_from_spec(bootstrap_spec)
        bootstrap_spec.loader.exec_module(bootstrap)
        origins_bytes = read_bound(controls / "source-origins.json", ORIGINS_SHA)
        origins = json.loads(origins_bytes)
        runtime_bytes = read_bound(args.runtime_manifest, RUNTIME_SHA)
        read_bound(args.runner, RUNNER_SHA)
        contract = read_bound(controls / "Row649Contract.lean", CONTRACT_SHA)
        (output / "source-origins.json").write_bytes(origins_bytes)
        (output / "prior-failure-summary.json").write_bytes(
            read_bound(controls / "prior-failure-summary.json", PRIOR_FAILURE_SHA))
        shutil.copyfile(Path(__file__), output / "reconstruct.py")
        result["control_sha256"] = sha(Path(__file__).read_bytes())
        spec = importlib.util.spec_from_file_location("exact_canonical_runner", args.runner)
        runner = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(runner)
        toolchain = args.toolchain.resolve(strict=True)
        result["runtime_before"] = runner.check_runtime(toolchain, json.loads(runtime_bytes))
        result["materialized_inputs"] = [fetch_input(entry, project) for entry in origins["entries"]]
        contract_path = project / "review/Row649Contract.lean"
        contract_path.parent.mkdir()
        contract_path.write_bytes(contract)
        transformed_templates(project)
        environment = {"PATH": str(toolchain / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(project),
                       "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(output / "tmp")}
        (output / "tmp").mkdir()
        recorder = runner.Recorder(generation, project, environment, 3500)
        strict = [str(toolchain / "bin/lean"), "--trust=0", "-j1", "-DElab.async=false",
                  "-DwarningAsError=true", "-M3500"]
        for path in DEPENDENCIES:
            recorder.run("generation-input-" + Path(path).stem,
                         strict + ["-o", str(Path(path).with_suffix(".olean")), path], 300)
        recorder.run("untrusted-original-cursors", strict + ["--run", "GenerateRow649.lean"], 300)
        recorder.run("original-module-emitter", [sys.executable, "generate_modules.py"], 300)
        original_manifest = project / "row649-generated-manifest.json"
        read_bound(original_manifest, PRE_OUTAGE_MANIFEST_SHA)
        read_bound(project / PREFIX / "Segment09.lean", FAILED_SEGMENT_SHA)
        result["newly_reconstructed_original_matches_recorded_manifest"] = True
        result["original_generated_manifest_sha256"] = PRE_OUTAGE_MANIFEST_SHA
        # Preserve this newly generated original candidate BEFORE changing it.
        shutil.copytree(project, output / "new-original-reconstruction")
        recorder.run("midpoint-input-cursors",
                     strict + ["-o", PREFIX + "Cursors.olean", PREFIX + "Cursors.lean"], 300)
        midpoint_generator(project)
        recorder.run("untrusted-midpoint09", strict + ["--run", "GenerateMidpoint09.lean"], 300)
        result["split"] = emit_split(project)
        manifest = make_manifest(project, os.environ.get("GITHUB_SHA"))
        runner.validate_manifest(manifest)
        runner.check_sources(project, manifest)
        manifest_path = output / "canonical-source-manifest.json"
        write_json(manifest_path, manifest)
        manifest_sha = sha(manifest_path.read_bytes())
        result["canonical_manifest_sha256"] = manifest_sha
        result["canonical_modules"] = len(manifest["sources"])
        result["canonical_axiom_targets"] = len(manifest["axiom_targets"])
        result["original_cursor_bytes_unchanged"] = (
            (project / PREFIX / "Cursors.lean").read_bytes() ==
            (output / "new-original-reconstruction" / PREFIX / "Cursors.lean").read_bytes())
        require(result["original_cursor_bytes_unchanged"], "Original cursors changed during split")
        for i in range(20):
            if i != 9:
                rel = PREFIX + f"Segment{i:02}.lean"
                require((project / rel).read_bytes() == (output / "new-original-reconstruction" / rel).read_bytes(),
                        "An unrelated segment changed")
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
        result["outer_canonical_wall_seconds"] = 7200
        with stdout_path.open("wb") as stdout, stderr_path.open("wb") as stderr:
            canonical_process = subprocess.Popen(argv, cwd=output, env=environment,
                stdin=subprocess.DEVNULL, stdout=stdout, stderr=stderr, start_new_session=True)
            deadline = time.monotonic() + 7200
            while True:
                observed = bootstrap.descendants(observed | {canonical_process.pid})
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    result["outer_timeout"] = True
                    result["descendant_cleanup"] = bootstrap.terminate_tree(canonical_process, observed)
                    result["canonical_exit_code"] = canonical_process.returncode
                    raise RuntimeError("Outer canonical timeout; per-command300s limits were not raised")
                try:
                    canonical_code = canonical_process.wait(timeout=min(20, remaining))
                    break
                except subprocess.TimeoutExpired:
                    commands_path = canonical_output / "commands.json"
                    if commands_path.exists():
                        try:
                            current = json.loads(commands_path.read_text())
                            print("Row649 canonical commands", len(current), "latest",
                                  current[-1]["label"], current[-1]["status"], flush=True)
                        except (ValueError, KeyError, IndexError):
                            pass
        result["canonical_exit_code"] = canonical_code
        require(canonical_code == 0, "Canonical gate failed")
        final_receipt = json.loads((canonical_output / "result.json").read_text())
        require(final_receipt["status"] == "passed" and final_receipt["commands_passed"] == 61 and
                final_receipt["commands_total"] == 61 and len(final_receipt["axiom_reports"]) == 45,
                "Incomplete canonical receipt")
        require(final_receipt["source_manifest_sha256"] == manifest_sha and
                final_receipt["runner_sha256"] == RUNNER_SHA and
                final_receipt["runtime_manifest_sha256"] == RUNTIME_SHA and
                final_receipt["scope"] == manifest["scope"] and final_receipt.get("finished_utc"),
                "Canonical receipt identities differ or result is incomplete")
        require(final_receipt["stock_checker_verdict"] is None and
                final_receipt["upstream_publication"] is None, "Out-of-scope canonical verdict")
        result["canonical_receipt_sha256"] = sha((canonical_output / "result.json").read_bytes())
        require(sha(Path(__file__).read_bytes()) == result["control_sha256"], "Control changed")
        read_bound(controls / "source-origins.json", ORIGINS_SHA)
        read_bound(controls / "Row649Contract.lean", CONTRACT_SHA)
        read_bound(args.runtime_manifest, RUNTIME_SHA)
        read_bound(args.runner, RUNNER_SHA)
        read_bound(controls / "runtime_bootstrap.py", BOOTSTRAP_SHA)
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
        print(json.dumps({"status": result["status"], "row": 649,
                          "receipt": str(output / "reconstruction-result.json"),
                          "failure": result.get("failure")}), flush=True)
    return 0 if result["status"] == "passed" else 1


def interrupted(signum, _frame):
    raise InterruptedError(f"Received signal {signum}")


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    sys.exit(main())
