#!/usr/bin/env python3
"""Bounded, source-bound replay of the exact original E1052 packet row758.

Prepared offline by sess-20261214-0603-a4gm. A prepared control is not evidence
of a successful proof. Acceptance is written only after all 48 actual module
compiles, all 48 actual target-only native replays, the exact version check,
and the 3+6+35 named standard-axiom reports have succeeded.
"""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, as_completed
import argparse
import datetime as dt
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import threading
import time
import traceback

SESSION = "sess-20261214-0603-a4gm"
CI_PATH = "verification/erdos1052/session-a4gm/row758/ci"
WORKFLOW_PATH = ".github/workflows/e1052-row758-a4gm.yml"
PREFIX = "lemmas.E1052SessionA4gm.Row758."
ORIGINAL_COMMIT = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
LEAN_VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
ARCHIVE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
COMMON = [
    "PureNumericDefault",
    "lemmas.H3ResidualF2f3.Composition",
    "lemmas.H3SegmentedF2f3.Adapter",
    "PackedWorklist",
    "lemmas.E1052SessionA4gm.Expand",
    "lemmas.E1052SessionA4gm.PackedAdvance",
    "lemmas.E1052SessionA4gm.ScanBridge",
    "lemmas.E1052SessionA4gm.Row696.Composition",
]
PREPARE = [PREFIX + "Binding", PREFIX + "Checkpoints"]
SEGMENTS = [PREFIX + "Seg%03d" % i for i in range(35)]
FINAL = [PREFIX + "Accepted", PREFIX + "ExpectedTypes", PREFIX + "SegmentAxioms"]
INVENTORY = COMMON + PREPARE + SEGMENTS + FINAL
CONTRACT_NAMES = [
    "E1052SessionA4gm.Row758.position",
    "E1052SessionA4gm.Row758.accepted",
    "E1052SessionA4gm.Row758.closed",
    "E1052SessionA4gm.Row758.ExpectedTypes.literal_position",
    "E1052SessionA4gm.Row758.ExpectedTypes.literal_original_acceptance",
    "E1052SessionA4gm.Row758.ExpectedTypes.literal_semantic_closure",
]
SEGMENT_NAMES = ["E1052SessionA4gm.Row758.checked%03d" % i for i in range(35)]
SCANNER_NAMES = ["E1052H3Ced9.PackedWorklist." + name for name in ("scan_sound", "sound", "single")]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINNED_ORIGINAL_HASHES = {
    "PureNumericDefault": "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c",
    "lemmas.H3ResidualF2f3.Composition": "ce3b02f31ab334518261f09366ea86b3ce5b3bce84240d26e186d4603868739b",
    "lemmas.H3SegmentedF2f3.Adapter": "3b7b42499731c54f0c8129218c6cae99e75accc320ec052b31f1465f3d4cad4f",
    "PackedWorklist": "bc833e45c4d77163ad927082ac995bc84d38f501e1e8c8af7e314eef5ab16a65",
    PREFIX + "Checkpoints": "038914c9e46e32348b119917e31176b6288213ef952f51df695f555dd1f20aa0",
}
LIMITS = {"lean_heap_mib": 1800, "rss_limit_mib": 2200,
          "command_timeout_seconds": 300, "driver_timeout_seconds": 2400,
          "rss_poll_seconds": 0.05, "parallel_segment_workers": 2}

def utc():
    return dt.datetime.now(dt.timezone.utc).isoformat()

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def atomic_json(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)

def safe_file(root, relative):
    rel = Path(relative)
    require(not rel.is_absolute() and ".." not in rel.parts, "Unsafe relative source path")
    path = root / rel
    require(path.is_file() and not path.is_symlink(), "Missing or symlink source: " + str(path))
    require(path.resolve().is_relative_to(root.resolve()), "Source escapes checkout")
    return path

def process_group_rss_kib(pgid):
    total = 0
    for process in Path("/proc").glob("[0-9]*"):
        try:
            fields = (process / "stat").read_text().rpartition(") ")[2].split()
            if int(fields[2]) == pgid:
                total += next((int(line.split()[1]) for line in
                               (process / "status").read_text().splitlines()
                               if line.startswith("VmRSS:")), 0)
        except (FileNotFoundError, PermissionError, ProcessLookupError, ValueError, IndexError):
            continue
    return total

def terminate_group(process):
    """Clean up the known child group from the same runner, even on interruption."""
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        pass
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.wait(timeout=5)
    # A parent can exit before one of its descendants. Clean the original group.
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass

def strip_comments(text):
    """Remove nested Lean comments without interpreting or rewriting source."""
    out = []
    index, depth = 0, 0
    while index < len(text):
        if depth:
            if text.startswith("/-", index):
                depth += 1
                index += 2
            elif text.startswith("-/", index):
                depth -= 1
                index += 2
            else:
                out.append("\n" if text[index] == "\n" else " ")
                index += 1
        elif text.startswith("/-", index):
            depth = 1
            out.append(" ")
            index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text[index] == '"':
            out.append(" ")
            index += 1
            while index < len(text):
                if text[index] == "\\":
                    index += 2
                elif text[index] == '"':
                    index += 1
                    break
                else:
                    out.append("\n" if text[index] == "\n" else " ")
                    index += 1
        else:
            out.append(text[index])
            index += 1
    require(depth == 0, "Unclosed source comment")
    return "".join(out)

def axiom_reports(text, expected_names):
    pattern = re.compile(
        r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
        re.DOTALL)
    reports, position = [], 0
    for match in pattern.finditer(text):
        require(not text[position:match.start()].strip(), "Unexpected axiom-audit output")
        names = [] if match.group(2) is None else [
            value.strip() for value in match.group(2).split(",") if value.strip()]
        require(len(names) == len(set(names)), "Repeated axiom in report")
        require(set(names) <= STANDARD_AXIOMS, "Unapproved axiom: " + repr(names))
        reports.append({"theorem": match.group(1), "axioms": names})
        position = match.end()
    require(not text[position:].strip(), "Unparsed axiom-audit output")
    require([item["theorem"] for item in reports] == expected_names,
            "Missing, reordered, duplicated or unexpected named axiom report")
    return reports

class Gate:
    def __init__(self, args):
        self.args = args
        self.out = args.out.resolve()
        self.out.mkdir(parents=True, exist_ok=True)
        self.native = self.out / "native"
        self.logs = self.out / "logs"
        self.logs.mkdir(exist_ok=True)
        self.lock = threading.RLock()
        self.stop = threading.Event()
        self.started = time.monotonic()
        self.env = dict(os.environ)
        self.env.pop("LEAN_PATH", None)
        self.env.pop("LEAN_SRC_PATH", None)
        self.env.pop("LEAN_SYSROOT", None)
        self.env["LEAN_PATH"] = str(self.native)
        self.env["LEAN_NUM_THREADS"] = "1"
        self.env["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.1"
        self.receipt = {
            "schema_version": 1, "session_id": SESSION,
            "scope": "Exact original packet row758 only",
            "status": "in_progress", "accepted_original_row": False,
            "official_stock_checked": False, "registered_H3_proved": False,
            "root_theorem_proved": False, "started_utc": utc(),
            "limits": LIMITS, "expected_module_order": INVENTORY,
            "expected_module_count": 48, "expected_segment_count": 35,
            "expected_compile_and_replay_gates": 96,
            "expected_named_axiom_reports": 44,
            "workflow": {key: os.environ.get(key) for key in
                ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID",
                 "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_REF", "GITHUB_JOB")},
            "environment": {key: self.env[key] for key in
                ("LEAN_PATH", "LEAN_NUM_THREADS", "ELAN_TOOLCHAIN")},
            "commands": [], "modules": {}, "controls": {}, "errors": [],
        }
        self.save()

    def save(self):
        with self.lock:
            atomic_json(self.out / "receipt.json", self.receipt)

    def run(self, label, command, cwd, kind):
        require(re.fullmatch(r"[A-Za-z0-9_.-]+", label), "Unsafe command label")
        with self.lock:
            require(not any(item["label"] == label for item in self.receipt["commands"]),
                    "Duplicate command gate")
            record = {"label": label, "kind": kind, "argv": [str(x) for x in command],
                      "cwd": str(cwd), "started_utc": utc(), "status": "in_progress",
                      "exit_code": None, "peak_sampled_rss_kib": 0,
                      "timed_out": False, "memory_limit_hit": False,
                      "interrupted": False, "cancelled_after_other_failure": False}
            self.receipt["commands"].append(record)
            self.save()
        stdout = self.logs / (label + ".stdout")
        stderr = self.logs / (label + ".stderr")
        samples = self.logs / (label + ".rss.jsonl")
        start, process, error = time.monotonic(), None, None
        try:
            with stdout.open("wb") as output, stderr.open("wb") as errors, samples.open("w") as rss_log:
                require(not self.stop.is_set(), "Another gate failed before launch")
                require(time.monotonic() - self.started < LIMITS["driver_timeout_seconds"],
                        "Driver deadline expired before launch")
                process = subprocess.Popen(record["argv"], cwd=cwd, env=self.env,
                                           stdout=output, stderr=errors, start_new_session=True)
                with self.lock:
                    record["pid"] = process.pid
                    self.save()
                while process.poll() is None:
                    now = time.monotonic()
                    rss = process_group_rss_kib(process.pid)
                    record["peak_sampled_rss_kib"] = max(record["peak_sampled_rss_kib"], rss)
                    rss_log.write(json.dumps({"elapsed_seconds": now - start, "rss_kib": rss}) + "\n")
                    rss_log.flush()
                    record["memory_limit_hit"] = rss > LIMITS["rss_limit_mib"] * 1024
                    record["timed_out"] = (now - start > LIMITS["command_timeout_seconds"]
                        or now - self.started > LIMITS["driver_timeout_seconds"])
                    record["cancelled_after_other_failure"] = self.stop.is_set()
                    if (record["memory_limit_hit"] or record["timed_out"]
                            or record["cancelled_after_other_failure"]):
                        terminate_group(process)
                        break
                    time.sleep(LIMITS["rss_poll_seconds"])
                process.wait()
        except BaseException as exc:
            error = repr(exc)
            record["interrupted"] = isinstance(exc, (KeyboardInterrupt, SystemExit))
            raise
        finally:
            if process is not None:
                terminate_group(process)
                record["exit_code"] = process.returncode
            with self.lock:
                record.update(finished_utc=utc(), wall_seconds=time.monotonic() - start)
                for name, path in (("stdout", stdout), ("stderr", stderr), ("rss", samples)):
                    if path.exists():
                        record[name + "_file"] = str(path.relative_to(self.out))
                        record[name + "_sha256"] = digest(path)
                        record[name + "_bytes"] = path.stat().st_size
                if error:
                    record["error"] = error
                record["status"] = "passed" if (
                    record["exit_code"] == 0 and not error
                    and not record["timed_out"] and not record["memory_limit_hit"]
                    and not record["interrupted"] and not record["cancelled_after_other_failure"]) else "failed"
                self.save()
            print(json.dumps({key: record[key] for key in
                ("label", "status", "exit_code", "wall_seconds", "peak_sampled_rss_kib")}), flush=True)
        require(record["status"] == "passed", "Command failed: " + label)
        return stdout.read_text(), stderr.read_text()

    def bind_inputs(self):
        controls = self.args.control.resolve()
        candidate = self.args.candidate.resolve()
        original = self.args.original.resolve()
        manifest_path = safe_file(controls, CI_PATH + "/manifest.json")
        launch_path = safe_file(controls, CI_PATH + "/launch.json")
        manifest = json.loads(manifest_path.read_text())
        launch = json.loads(launch_path.read_text())
        self.manifest = manifest
        self.roots = {"candidate": candidate, "original": original, "control": controls}
        require(launch.get("enabled") is True, "Inactive launch: no verification performed")
        require(launch.get("session_id") == SESSION, "Wrong launch owner")
        require(launch.get("candidate_commit") == manifest.get("candidate_commit"), "Launch/source mismatch")
        require(re.fullmatch(r"[0-9a-f]{40}", manifest["candidate_commit"]), "Bad candidate commit")
        require(manifest.get("original_commit") == ORIGINAL_COMMIT, "Original commit changed")
        require(manifest.get("limits") == LIMITS, "Verification limits changed")
        require(manifest.get("lean_archive_sha256") == ARCHIVE_SHA256, "Archive pin changed")
        require(manifest.get("canonical_formal_conjectures_commit") ==
                "9097e2f90e66d2f6244209cb1c07f7120d17ec53", "Canonical FC pin changed")
        require(manifest.get("canonical_mathlib_commit") ==
                "0df444a360eaa60ab8c11dca51a86af692955474", "Canonical Mathlib pin changed")
        require([item["module"] for item in manifest["modules"]] == INVENTORY,
                "Exact 48-module ordered inventory changed")
        for label, root, expected in (
            ("control", controls, os.environ.get("GITHUB_SHA")),
            ("candidate", candidate, manifest["candidate_commit"]),
            ("original", original, ORIGINAL_COMMIT)):
            output, errors = self.run("git-head-" + label, ["git", "rev-parse", "HEAD"], root, "source-binding")
            require(expected and output == expected + "\n" and not errors, "Wrong checkout: " + label)
        for relative in (CI_PATH + "/verify.py", CI_PATH + "/manifest.json",
                         CI_PATH + "/launch.json", CI_PATH + "/SegmentAxioms.lean", WORKFLOW_PATH):
            source = safe_file(controls, relative)
            snapshot = self.out / "controls" / relative
            snapshot.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, snapshot)
            self.receipt["controls"][relative] = {"sha256": digest(source), "bytes": source.stat().st_size}
        require(Path(__file__).resolve() == safe_file(controls, CI_PATH + "/verify.py").resolve(),
                "Driver did not come from the checked control revision")
        require(not self.native.exists(), "Object root must start empty; no inherited cache is allowed")
        self.native.mkdir()
        known = set()
        for spec in manifest["modules"]:
            module = spec["module"]
            require(spec["origin"] in self.roots, "Unknown source origin")
            source = safe_file(self.roots[spec["origin"]], spec["source"])
            require(digest(source) == spec["sha256"] and source.stat().st_size == spec["bytes"],
                    "Source bytes changed: " + module)
            if module in PINNED_ORIGINAL_HASHES:
                require(spec["sha256"] == PINNED_ORIGINAL_HASHES[module], "Original source pin changed")
            text = source.read_text()
            code = strip_comments(text)
            require(not re.search(r"\b(sorry|admit|native_decide|axiom)\b", code),
                    "Forbidden proof token: " + module)
            imports = []
            for declaration in re.findall(r"(?m)^\s*import\s+([^\n]+)$", code):
                imports.extend(declaration.split())
            require(all(item == "Init" or item.startswith("Init.") or item in known for item in imports),
                    "Unstaged or forward non-core import: " + module)
            relative = Path(*module.split(".")).with_suffix(".lean")
            target = self.native / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(source.read_bytes())
            require(digest(target) == spec["sha256"], "Staging changed source bytes")
            self.receipt["modules"][module] = {
                **spec, "staged_source": str(target.relative_to(self.out)),
                "imports": imports, "status": "pending", "compile_passed": False,
                "target_replay_passed": False,
            }
            known.add(module)
        for item in manifest["evidence_inputs"]:
            source = safe_file(self.roots[item["origin"]], item["source"])
            require(digest(source) == item["sha256"] and source.stat().st_size == item["bytes"],
                    "Evidence input changed: " + item["source"])
            destination = self.out / "inputs" / item["source"]
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(source.read_bytes())
        metadata = json.loads(safe_file(candidate, manifest["witness_metadata_path"]).read_text())
        points = metadata["checkpoints"]
        require(metadata["status"] == "UNTRUSTED_WITNESSES_ONLY", "Witness status changed")
        require(metadata["segments"] == 35 and metadata["total_fuel_budget"] == 1052,
                "Wrong segment/fuel count")
        require(metadata["packet_index"] == 758 and metadata["original_table_index"] == 232
                and metadata["base"] == 9397 and metadata["mode"] == "ordinary", "Wrong literal row")
        require(len(points) == 36 and [item["name"] for item in points] ==
                ["c%03d" % i for i in range(36)], "Missing or reordered full cursors")
        require([item["fuel_from_previous"] for item in points] == [0,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,32,26,1,1],
                "Changed segment partition or dropped zero-word actions")
        require(points[33]["pending_count"] == 2 and points[33]["word_decimal"] == "0"
                and points[35]["pending_count"] == 0 and points[35]["word_decimal"] == "0",
                "Premature zero-word termination")
        self.receipt["candidate_commit"] = manifest["candidate_commit"]
        self.receipt["original_commit"] = ORIGINAL_COMMIT
        self.receipt["canonical_pins"] = {
            "formal_conjectures": manifest["canonical_formal_conjectures_commit"],
            "mathlib": manifest["canonical_mathlib_commit"],
            "mathlib_cache_used": False, "proof_imports": "Pinned Lean Init closure only",
        }
        self.receipt["source_binding_passed"] = True
        self.save()

    def install(self):
        root = Path(os.environ["RUNNER_TEMP"]).resolve() / "e1052-row758-a4gm-lean"
        require(not root.exists(), "Toolchain directory must start empty")
        root.mkdir()
        archive = root / "lean.tar.zst"
        output, errors = self.run("install-download", [
            "curl", "--fail", "--location", "--silent", "--show-error",
            "--retry", "2", "--retry-max-time", "240", "--max-time", "180",
            "--output", archive, ARCHIVE_URL], root, "toolchain")
        require(not output and not errors, "Archive download produced diagnostics")
        require(digest(archive) == ARCHIVE_SHA256, "Unverified Lean archive")
        output, errors = self.run("install-extract",
            ["tar", "--zstd", "-xf", archive, "-C", root], root, "toolchain")
        require(not output and not errors, "Archive extraction produced diagnostics")
        self.bin = root / "lean-4.33.1-linux" / "bin"
        require((self.bin / "lean").is_file() and (self.bin / "leanchecker").is_file(),
                "Missing release executables")
        self.env["PATH"] = str(self.bin) + os.pathsep + self.env.get("PATH", "")
        output, errors = self.run("lean-version", [self.bin / "lean", "--version"], self.native, "version")
        require(output == LEAN_VERSION + "\n" and not errors, "Exact Lean version mismatch")
        self.receipt["toolchain"] = {
            "release_url": ARCHIVE_URL, "verified_archive_sha256": digest(archive),
            "lean_version": output.rstrip("\n"),
            "binary_sha256": {name: digest(self.bin / name) for name in ("lean", "leanchecker")},
            "executable_directory": str(self.bin),
        }
        atomic_json(self.out / "toolchain.json", self.receipt["toolchain"])
        archive.unlink()
        self.save()

    def check_module(self, module):
        require(module in INVENTORY, "Unrequested module")
        entry = self.receipt["modules"][module]
        require(entry["status"] == "pending", "Duplicate module execution")
        source = self.out / entry["staged_source"]
        obj = source.with_suffix(".olean")
        require(not obj.exists(), "Stale object before compile: " + module)
        require(digest(source) == entry["sha256"], "Source changed before compile")
        output, errors = self.run("compile-" + module, [
            self.bin / "lean", "-j1", "-DElab.async=false", "-DwarningAsError=true",
            "-M1800", "-o", obj, source.relative_to(self.native)], self.native, "compile")
        require(not errors, "Compile stderr: " + module)
        audit_names = (SCANNER_NAMES if module == "PackedWorklist" else
                       CONTRACT_NAMES if module == PREFIX + "ExpectedTypes" else
                       SEGMENT_NAMES if module == PREFIX + "SegmentAxioms" else None)
        reports = None
        if audit_names is None:
            require(not output, "Strict compile output: " + module)
        else:
            reports = axiom_reports(output, audit_names)
        require(obj.is_file(), "Compiler did not produce object: " + module)
        require(digest(source) == entry["sha256"], "Source changed during compile")
        with self.lock:
            if reports is not None:
                entry["axiom_reports"] = reports
            entry["object_sha256"] = digest(obj)
            entry["object_bytes"] = obj.stat().st_size
            entry["compile_passed"] = True
            self.save()
        output, errors = self.run("kernel-" + module,
            [self.bin / "leanchecker", "--verbose", module], self.native, "target-only-kernel-replay")
        require(output == "replaying " + module + "\n" and not errors,
                "Unexpected target replay output: " + module)
        require(digest(obj) == entry["object_sha256"], "Object changed during replay")
        with self.lock:
            entry["target_replay_passed"] = True
            entry["status"] = "accepted_scoped_module"
            self.save()

    def check_lane(self, modules):
        try:
            for module in modules:
                require(not self.stop.is_set(), "Another segment lane failed")
                self.check_module(module)
        except BaseException:
            self.stop.set()
            raise

    def verify(self):
        for module in COMMON + PREPARE:
            self.check_module(module)
        # Two independent lanes. Within each lane, compilation and target replay
        # are sequential, so at most two Lean/checker children exist at a time.
        with ThreadPoolExecutor(max_workers=2) as executor:
            futures = [executor.submit(self.check_lane, lane)
                       for lane in (SEGMENTS[:18], SEGMENTS[18:])]
            try:
                for future in as_completed(futures):
                    future.result()
            except BaseException:
                self.stop.set()
                raise
        for module in FINAL:
            self.check_module(module)
        require(list(self.receipt["modules"]) == INVENTORY, "Final inventory mismatch")
        expected_labels = {"lean-version"}
        for module in INVENTORY:
            item = self.receipt["modules"][module]
            require(item["status"] == "accepted_scoped_module"
                    and item["compile_passed"] is True and item["target_replay_passed"] is True,
                    "Missing actual compile/replay: " + module)
            source = self.out / item["staged_source"]
            require(digest(source) == item["sha256"], "Final source digest mismatch")
            require(digest(source.with_suffix(".olean")) == item["object_sha256"],
                    "Final object digest mismatch")
            expected_labels.update(("compile-" + module, "kernel-" + module))
        proof_commands = [item for item in self.receipt["commands"]
                          if item["kind"] in ("compile", "target-only-kernel-replay", "version")]
        require(len(proof_commands) == 97 and {item["label"] for item in proof_commands} == expected_labels,
                "The exact 97 version/compile/replay gates did not all execute")
        require(all(item["status"] == "passed" and item["exit_code"] == 0 for item in proof_commands),
                "Nonzero or incomplete proof gate")
        reports = [report for module in ["PackedWorklist", *FINAL[1:]]
                   for report in self.receipt["modules"][module]["axiom_reports"]]
        require(len(reports) == 44, "Incomplete named axiom audit")
        self.receipt.update(status="accepted_original_row_kernel_replayed_exact_segments",
                            accepted_original_row=True, actual_segment_count=35,
                            actual_module_count=48, actual_successful_proof_gate_count=97,
                            actual_named_axiom_reports=44,
                            target_replay_semantics="Each module independently replayed without --fresh; every non-core import was separately rebuilt and replayed in this same run.",
                            exit_code=0)
        self.save()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("control", "candidate", "original", "out"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    gate = Gate(args)
    def interrupt(signum, frame):
        gate.stop.set()
        raise KeyboardInterrupt("Signal " + str(signum))
    signal.signal(signal.SIGINT, interrupt)
    signal.signal(signal.SIGTERM, interrupt)
    try:
        require(sys.version_info >= (3, 11), "Python 3.11+ is required")
        require(os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work", "Wrong repository")
        gate.bind_inputs()
        gate.install()
        gate.verify()
    except BaseException as exc:
        gate.stop.set()
        gate.receipt.update(status="failed", accepted_original_row=False, exit_code=1)
        gate.receipt["errors"].append({"type": type(exc).__name__, "message": str(exc), "utc": utc()})
        (gate.out / "failure.traceback").write_text(traceback.format_exc())
    finally:
        gate.receipt["finished_utc"] = utc()
        gate.receipt["wall_seconds"] = time.monotonic() - gate.started
        gate.save()
    print(json.dumps({key: gate.receipt.get(key) for key in
        ("status", "accepted_original_row", "actual_module_count", "actual_segment_count",
         "actual_successful_proof_gate_count", "errors")}), flush=True)
    return gate.receipt["exit_code"]

if __name__ == "__main__":
    raise SystemExit(main())
