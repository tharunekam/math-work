#!/usr/bin/env python3
"""Generate untrusted exact-row708 witnesses, then replay a fresh proof closure.

Session sess-20261214-0606-b3e8. Original authorship is preserved.
No generated value is accepted before the independent literal contract,
every strict module compile, every kernel replay, and the axiom audit pass.
"""
from __future__ import annotations
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import traceback

sys.dont_write_bytecode = True


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(part)
    return h.hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def binding(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def check_pin(root, pin):
    path = root / pin["source_path"]
    need(path.is_file() and not path.is_symlink(), "Missing ordinary pinned file: " + str(path))
    need(path.resolve().is_relative_to(root), "Input path escapes root")
    actual = binding(path)
    need(all(actual[k] == pin[k] for k in actual), "Input pin mismatch: " + str(path))
    return path


def copy_file(source, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)


def export_text(output):
    """Bounded exact text transport; it never changes a proof verdict."""
    critical = [
        "pipeline-result.json", "input-binding.json", "source-manifest.json",
        "verification/result.json", "verification/commands.json",
        "bootstrap/row708-generated-manifest.json", "bootstrap-receipts/commands.json",
        "verification/project/review/Row708Contract.lean",
        "verification/project/lemmas/E1052SessionB3e8/Row708/Final.lean",
        "verification/project/VerificationAxiomAudit.lean"]
    for directory in ["verification", "bootstrap-receipts"]:
        ledger = output / directory / "commands.json"
        if ledger.exists():
            for command in json.loads(ledger.read_text()):
                for field in ("stdout", "stderr", "resources"):
                    item = command.get(field)
                    if item is None:
                        continue
                    path = output / directory / item["path"]
                    need(path.resolve().is_relative_to(output.resolve())
                         and path.is_file() and not path.is_symlink(), "Invalid recorded stream path")
                    need(path.stat().st_size == item["bytes"] and sha(path) == item["sha256"],
                         "Recorded raw stream changed: " + directory + "/" + item["path"])
        logs = output / directory / "logs"
        if logs.exists():
            critical += [str(p.relative_to(output)) for p in sorted(logs.iterdir())
                         if p.suffix in {".stdout", ".stderr", ".jsonl"}]
    payload = {"schema_version": 1, "scope": "exact text transport; original verdicts unchanged",
               "files": {}, "omitted": [], "max_json_bytes": 1000000}
    for name in critical:
        path = output / name
        if not path.is_file():
            continue
        raw = path.read_bytes()
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            payload["omitted"].append({"path": name, **binding(path), "reason": "non-UTF8"})
            continue
        item = {"text": text, **binding(path)}
        payload["files"][name] = item
        if len(json.dumps(payload, ensure_ascii=True).encode()) > 850000:
            del payload["files"][name]
            payload["omitted"].append({"path": name, **binding(path), "reason": "bounded transport; full artifact retained"})
    encoded = json.dumps(payload, ensure_ascii=True, sort_keys=True)
    need(len(encoded.encode()) <= 1000000, "Text transport exceeds its explicit bound")
    print("H3_ROW708_EVIDENCE_JSON=" + encoded, flush=True)
    source_base = output / "proof-source"
    if not (source_base / "lemmas" / "E1052SessionB3e8" / "Row708").exists():
        source_base = output / "bootstrap"
    source_roots = [source_base / "lemmas" / "E1052SessionB3e8" / "Row708",
                    source_base / "review"]
    index = []
    for root in source_roots:
        if not root.exists():
            continue
        for path in sorted(root.rglob("*.lean")):
            raw = path.read_bytes()
            parts = [raw[n:n + 24000] for n in range(0, len(raw), 24000)] or [b""]
            entry = {"path": str(path.relative_to(output)), **binding(path), "parts": len(parts)}
            index.append(entry)
            for number, part in enumerate(parts):
                chunk = {**entry, "index": number, "encoding": "base64",
                         "data": base64.b64encode(part).decode("ascii"),
                         "part_sha256": hashlib.sha256(part).hexdigest()}
                line = json.dumps(chunk, sort_keys=True)
                need(len(line.encode()) < 50000, "Source transport chunk exceeds bound")
                print("H3_ROW708_SOURCE_CHUNK=" + line, flush=True)
    write_json(output / "source-transport-index.json", index)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--support", type=Path, required=True)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    support = args.support.resolve(strict=True)
    original = args.original.resolve(strict=True)
    output = args.output.resolve()
    need(not output.exists(), "Never overwrite a previous row708 attempt")
    output.mkdir(parents=True)
    (output / "tmp").mkdir()
    result = {"schema_version": 1, "session_id": "sess-20261214-0606-b3e8",
              "status": "failed", "scope": "Exact original row708 only",
              "started_utc": datetime.now(timezone.utc).isoformat(),
              "whole_H3_proved": False, "stock_verdict": None, "upstream_publication": None}
    try:
        need(os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work", "Wrong repository event")
        need(os.environ.get("GITHUB_REF") == "refs/heads/swarm/problem-Erdos1052.erdos_1052", "Wrong branch event")
        for script in support.glob("*.py"):
            compile(script.read_bytes(), str(script), "exec")
        pins = json.loads((support / "pins.json").read_text())
        need(pins["claim_commit"] == "d879b5e3fc4b4968a7e7a5468568ad4f408fdcca", "Wrong ownership claim")
        need(pins["row"]["packet_index"] == 708 and pins["row"]["mode"] == "ordinary"
             and pins["row"]["base"] == 15661 and pins["row"]["original_index"] == 479, "Wrong exact row")
        need(sha(support / "verify.py") == pins["verifier_sha256"], "Changed previously verified worker")
        control_root = support.parents[3]
        control_head = subprocess.check_output(["git", "-C", str(control_root), "rev-parse", "HEAD"], text=True).strip()
        original_head = subprocess.check_output(["git", "-C", str(original), "rev-parse", "HEAD"], text=True).strip()
        need(control_head == os.environ["GITHUB_SHA"], "Harness checkout is not the triggering immutable head")
        need(original_head == pins["dependency_checkout_commit"], "Wrong immutable dependency checkout")
        result.update({"control_commit": control_head, "claim_commit": pins["claim_commit"],
                       "original_source_commit": pins["original_commit"],
                       "github_run_id": os.environ.get("GITHUB_RUN_ID"),
                       "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")})
        control_bindings = []
        owned_files = [p for p in sorted(support.rglob("*")) if p.is_file() or p.is_symlink()]
        owned_files.append(control_root / ".github/workflows/e1052-row708-b3e8.yml")
        for path in owned_files:
            need(path.is_file() and not path.is_symlink(), "Owned source is not an ordinary file")
            rel = str(path.relative_to(control_root))
            expected_blob = subprocess.check_output(
                ["git", "-C", str(control_root), "rev-parse", control_head + ":" + rel], text=True).strip()
            actual = binding(path)
            need(actual["git_blob"] == expected_blob, "Owned support differs from event Git blob: " + rel)
            control_bindings.append({"path": rel, **actual})
        copied_support = output / "support"
        shutil.copytree(support, copied_support)
        copy_file(control_root / ".github/workflows/e1052-row708-b3e8.yml", output / "workflow.yml")
        support_bindings = [{"path": str(p.relative_to(copied_support)), **binding(p)}
                            for p in sorted(copied_support.rglob("*")) if p.is_file()]
        dependencies = [(pin, check_pin(original, pin)) for pin in pins["dependencies"]]
        original_cell = check_pin(original, pins["original_source"])
        original_manifest = check_pin(original, pins["original_manifest"])
        expected_row = dict(pins["row"])
        del expected_row["packet_index"]
        need(json.loads(original_manifest.read_text())["rows"][708] == expected_row, "Original manifest row changed")
        write_json(output / "input-binding.json", {
            "control_commit": control_head, "dependency_checkout_commit": original_head,
            "claim_commit": pins["claim_commit"], "original_row": pins["row"],
            "original_source": binding(original_cell), "original_manifest": binding(original_manifest),
            "support": support_bindings, "event_git_source_bindings": control_bindings,
            "generation_is_untrusted": True})

        api = runpy.run_path(str(copied_support / "verify.py"), run_name="row708_verifier_api")
        bootstrap_receipts = output / "bootstrap-receipts"
        bootstrap_receipts.mkdir()
        environment = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
                       "TMPDIR": str(output / "tmp")}
        recorder = api["Recorder"](bootstrap_receipts, output, environment, 3500)
        runtime_parent = Path(os.environ["RUNNER_TEMP"]) / ("row708-runtime-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])
        need(not runtime_parent.exists(), "Runtime directory is not fresh")
        runtime_parent.mkdir()
        archive = runtime_parent / "lean-4.33.1-linux.tar.zst"
        recorder.run("download-official-compiler", ["curl", "--fail", "--location", "--retry", "3",
                     "--output", str(archive), pins["lean"]["release_url"]], 1200)
        need(sha(archive) == pins["lean"]["release_sha256"], "Official compiler archive SHA256 mismatch")
        write_json(output / "compiler-archive.json", {"url": pins["lean"]["release_url"], "bytes": archive.stat().st_size, "sha256": sha(archive)})
        recorder.run("extract-official-compiler", ["tar", "--zstd", "-xf", str(archive), "-C", str(runtime_parent)], 300)
        archive.unlink()
        runtime = runtime_parent / "lean-4.33.1-linux"
        runtime_files = []
        for path in sorted(runtime.rglob("*")):
            rel = str(path.relative_to(runtime))
            if path.is_symlink():
                runtime_files.append({"path": rel, "kind": "symlink", "target": os.readlink(path)})
            elif path.is_file():
                runtime_files.append({"path": rel, "kind": "file", "bytes": path.stat().st_size, "sha256": sha(path)})
        runtime_manifest = {"schema_version": 1, **pins["lean"], "files": runtime_files}
        runtime_path = runtime / "runtime-manifest.json"
        write_json(runtime_path, runtime_manifest)
        result["runtime_checked_before_generation"] = api["check_runtime"](runtime, runtime_manifest)
        copy_file(runtime_path, output / "runtime-manifest.json")

        bootstrap = output / "bootstrap"
        bootstrap.mkdir()
        for pin, path in dependencies:
            copy_file(path, bootstrap / pin["project_path"])
        copy_file(copied_support / "GenerateRow708.lean", bootstrap / "GenerateRow708.lean")
        copy_file(copied_support / "generate_modules.py", bootstrap / "generate_modules.py")
        environment = {"PATH": str(runtime / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(bootstrap),
                       "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(output / "tmp")}
        recorder.project = bootstrap
        recorder.environment = environment
        lean = str(runtime / "bin/lean")
        strict = [lean, "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M3500"]
        for pin, _ in dependencies:
            obj = str(Path(pin["project_path"]).with_suffix(".olean"))
            command = recorder.run("bootstrap-" + pin["module"], strict + ["-o", obj, pin["project_path"]], 300)
            need(not recorder.text(command, "stdout") and not recorder.text(command, "stderr"), "Bootstrap compiler diagnostics")
        recorder.run("untrusted-cursor-generation", strict + ["--run", "GenerateRow708.lean"], 300)
        recorder.run("emit-kernel-obligations", [sys.executable, "-I", "-B", "-u", "generate_modules.py"], 60)
        generated = json.loads((bootstrap / "row708-generated-manifest.json").read_text())
        need(generated["original_manifest_index"] == 708 and generated["encoded_actions"] == 835
             and generated["original_position"] == 479 and generated["segment_fuel"] == 32
             and 1 <= generated["segments"] <= 64, "Generated shape differs from exact request")

        proof = output / "proof-source"
        proof.mkdir()
        sources = []
        for pin, path in dependencies:
            target = proof / pin["project_path"]
            copy_file(path, target)
            sources.append({"path": pin["project_path"], "module": pin["module"], **binding(target)})
        for entry in generated["files"]:
            rel = entry["path"]
            need(re.fullmatch(r"lemmas/E1052SessionB3e8/Row708/(Cursors|Segment[0-9]{2}|Final)\.lean", rel) is not None, "Generated path outside owned row")
            source = bootstrap / rel
            need(sha(source) == entry["sha256"], "Generated source hash changed")
            target = proof / rel
            copy_file(source, target)
            sources.append({"path": rel, "module": rel[:-5].replace("/", "."), **binding(target)})
        guard_path = "review/Row708Contract.lean"
        copy_file(copied_support / "Row708Contract.lean", proof / guard_path)
        sources.append({"path": guard_path, "module": "review.Row708Contract", **binding(proof / guard_path)})
        original_path = "inputs/OriginalCellOrdinary15661.lean"
        copy_file(original_cell, proof / original_path)
        target = "E1052SessionB3e8.Row708"
        axiom_targets = list(pins["helper_theorems"])
        axiom_targets += [target + "." + name for name in ["initial", "cutoff_exact"]]
        axiom_targets += [target + ".segment" + f"{n:02d}" for n in range(generated["segments"])]
        axiom_targets += [target + "." + name for name in ["residual_closed", "position", "accepted", "closed"]]
        axiom_targets += [target + "Review." + name for name in ["position_exact", "accepted_exact", "closed_exact"]]
        manifest = {"schema_version": 1, "session_id": pins["session_id"], "scope": pins["scope"],
                    "claim_commit": pins["claim_commit"], "source_commit": None,
                    "generation_control_commit": control_head,
                    "source_provenance": "Candidate sources are generated during this run and bound by exact byte hashes; not asserted present in the control Git commit.",
                    "sources": sources, "inputs": [{"path": original_path, **binding(proof / original_path)}],
                    "contract_module": "review.Row708Contract", "axiom_targets": axiom_targets}
        manifest_path = output / "source-manifest.json"
        write_json(manifest_path, manifest)
        api["validate_manifest"](manifest)
        recorder.run("fresh-independent-proof-gate",
                     [sys.executable, "-I", "-B", "-u", str(copied_support / "verify.py"),
                      "--source-root", str(proof), "--manifest", str(manifest_path),
                      "--manifest-sha256", sha(manifest_path), "--toolchain", str(runtime),
                      "--runtime-manifest", str(runtime_path), "--runtime-manifest-sha256", sha(runtime_path),
                      "--output", str(output / "verification"), "--memory-mib", "3500",
                      "--compile-seconds", "300", "--kernel-seconds", "300"], 7200)
        verdict = json.loads((output / "verification/result.json").read_text())
        need(verdict["status"] == "passed", "Independent proof gate did not pass")
        need(verdict["commands_passed"] == verdict["commands_total"] == 2 * len(sources) + 3, "Incomplete native proof gate")
        need(len(verdict["axiom_reports"]) == len(axiom_targets), "Incomplete exact axiom audit")
        for entry in support_bindings:
            need(binding(copied_support / entry["path"]) == {k: entry[k] for k in ("bytes", "sha256", "git_blob")}, "Support changed during run")
        result.update({"status": "passed", "row": pins["row"], "segments": generated["segments"],
                       "commands_passed": verdict["commands_passed"], "axiom_reports": len(axiom_targets),
                       "canonical_result_sha256": sha(output / "verification/result.json"),
                       "source_manifest_sha256": sha(manifest_path)})
    except BaseException as exc:
        result["failure"] = {"type": type(exc).__name__, "message": str(exc), "traceback": traceback.format_exc()}
    finally:
        result["finished_utc"] = datetime.now(timezone.utc).isoformat()
        write_json(output / "pipeline-result.json", result)
        try:
            export_text(output)
        except BaseException as exc:
            transport_failure = {"type": type(exc).__name__, "message": str(exc),
                                 "proof_verdict_unchanged": result["status"]}
            write_json(output / "transport-failure.json", transport_failure)
            print("H3_ROW708_TRANSPORT_FAILURE=" + json.dumps(transport_failure), flush=True)
        print("H3_ROW708_RESULT=" + json.dumps(result, sort_keys=True), flush=True)
    return 0 if result["status"] == "passed" else 1


if __name__ == "__main__":
    sys.exit(main())
