#!/usr/bin/env python3
"""Verify a frozen Init-only Lean proof closure and retain complete receipts.

This program never edits its input sources or reuses their .olean files.  It
checks caller-pinned manifests, copies source bytes into a new evidence
directory, compiles that copy, and invokes the genuine independent Lean
checker on each new module.  A timeout, resource limit, changed input, omitted
axiom report, or nonzero command is a failed run, never an accepted proof.

The manifest's scope is the only claimed result.  In particular this runner
does not produce a registered Open Math Agents stock-checker verdict.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shlex
import signal
import subprocess
import sys
import time
from datetime import datetime, timezone


TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
RELEASE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
RELEASE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
BINARY_SHA256 = {
    "bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAME_RE = re.compile(r"[A-Za-z_][A-Za-z_0-9']*(?:\.[A-Za-z_][A-Za-z_0-9']*)*\Z")
BAD_TOKENS = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b")
BAD_COMMANDS = re.compile(r"(?m)^\s*(?:#(?:eval|reduce|check|print|run|exit)\b|(?:run_cmd|initialize|builtin_initialize|elab|macro)\b)")


class VerificationFailure(RuntimeError):
    pass


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationFailure(message)


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def binding(data: bytes) -> dict:
    return {
        "bytes": len(data),
        "sha256": digest(data),
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
    }


def write_json(path: Path, value: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    temporary.replace(path)


def relative_path(text: str) -> Path:
    require(isinstance(text, str) and text != "", "Missing relative path")
    value = PurePosixPath(text)
    require(not value.is_absolute() and ".." not in value.parts and "." not in value.parts,
            f"Unsafe relative path: {text!r}")
    require(str(value) == text and "\\" not in text, f"Noncanonical path: {text!r}")
    return Path(*value.parts)


def source_path(root: Path, rel: str) -> Path:
    path = root / relative_path(rel)
    require(path.is_file() and not path.is_symlink(), f"Not an ordinary source file: {path}")
    require(path.resolve().is_relative_to(root), f"Source escapes root: {path}")
    return path


def read_pinned_json(path: Path, expected_sha256: str) -> tuple[dict, bytes]:
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha256) is not None,
            f"Invalid expected SHA-256 for {path}")
    data = path.read_bytes()
    require(digest(data) == expected_sha256, f"Manifest SHA-256 mismatch: {path}")
    value = json.loads(data)
    require(isinstance(value, dict), f"Manifest is not an object: {path}")
    return value, data


def code_only(text: str) -> str:
    """Mask nested Lean comments and strings while preserving line positions."""
    result = list(text)
    index = 0
    depth = 0
    in_string = False
    line_comment = False
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if line_comment:
            if char == "\n":
                line_comment = False
            else:
                result[index] = " "
        elif depth:
            if pair == "/-":
                result[index:index + 2] = "  "
                depth += 1
                index += 1
            elif pair == "-/":
                result[index:index + 2] = "  "
                depth -= 1
                index += 1
            elif char != "\n":
                result[index] = " "
        elif in_string:
            if char == "\\" and index + 1 < len(text):
                result[index:index + 2] = "  "
                index += 1
            else:
                if char == '"':
                    in_string = False
                if char != "\n":
                    result[index] = " "
        elif pair == "--":
            result[index:index + 2] = "  "
            line_comment = True
            index += 1
        elif pair == "/-":
            result[index:index + 2] = "  "
            depth = 1
            index += 1
        elif char == '"':
            result[index] = " "
            in_string = True
        index += 1
    require(not depth and not in_string, "Unterminated Lean comment or string")
    return "".join(result)


def source_audit(data: bytes, module: str, available: set[str]) -> dict:
    code = code_only(data.decode("utf-8"))
    bad = BAD_TOKENS.search(code)
    require(bad is None, f"Disallowed source token in {module}: {bad.group(0) if bad else ''}")
    bad = BAD_COMMANDS.search(code)
    require(bad is None, f"Unexpected executable/metaprogramming command in {module}: {bad.group(0) if bad else ''}")
    for name, value in re.findall(r"\bset_option\s+(warningAsError|Elab\.async)\s+(\S+)", code):
        require((name, value) in {("warningAsError", "true"), ("Elab.async", "false")},
                f"Strict option overridden in {module}: {name} {value}")
    imports = []
    for line in code.splitlines():
        match = re.fullmatch(r"\s*import\s+(.+?)\s*", line)
        if match:
            for imported in match.group(1).split():
                require(NAME_RE.fullmatch(imported) is not None, f"Unsupported import in {module}: {line}")
                require(imported == "Init" or imported.startswith("Init.") or imported in available,
                        f"Unpinned or out-of-order import {imported} in {module}")
                imports.append(imported)
    require(bool(imports), f"Module lacks a supported explicit import: {module}")
    return {"module": module, "imports": imports, "disallowed_tokens": [], "strict_options_preserved": True}


def check_runtime(root: Path, manifest: dict) -> dict:
    for name, expected in {
        "schema_version": 1, "toolchain": TOOLCHAIN, "compiler_commit": COMPILER_COMMIT,
        "release_sha256": RELEASE_SHA256, "release_url": RELEASE_URL,
    }.items():
        require(manifest.get(name) == expected, f"Runtime manifest has unexpected {name}")
    entries = manifest.get("files")
    require(isinstance(entries, list) and entries, "Empty runtime manifest")
    seen = set()
    total_bytes = 0
    for entry in entries:
        rel = entry["path"]
        require(rel not in seen, f"Duplicate runtime path {rel}")
        seen.add(rel)
        path = root / relative_path(rel)
        require(path.resolve().is_relative_to(root), f"Runtime path escapes root: {rel}")
        if entry["kind"] == "symlink":
            require(path.is_symlink() and os.readlink(path) == entry["target"], f"Changed runtime symlink: {rel}")
        else:
            require(entry["kind"] == "file" and path.is_file() and not path.is_symlink(), f"Missing runtime file: {rel}")
            require(path.stat().st_size == entry["bytes"] and file_digest(path) == entry["sha256"],
                    f"Changed runtime file: {rel}")
            total_bytes += entry["bytes"]
    for rel, expected in BINARY_SHA256.items():
        require(rel in seen and file_digest(root / rel) == expected, f"Wrong compiler/checker binary: {rel}")
    require("lib/lean/Init.olean" in seen, "Runtime missing genuine Init.olean")
    actual_paths = {str(path.relative_to(root)) for path in root.rglob("*") if path.is_file() or path.is_symlink()}
    require(actual_paths - {"archive.sha256", "runtime-manifest.json"} == seen,
            "Runtime contains missing or unpinned executable/library files")
    return {"checked_utc": utc_now(), "files_and_symlinks": len(entries), "regular_file_bytes": total_bytes,
            "toolchain": TOOLCHAIN, "compiler_commit": COMPILER_COMMIT, "release_sha256": RELEASE_SHA256,
            "binary_sha256": BINARY_SHA256, "status": "passed"}


def process_group_rss(group: int) -> tuple[int, list[int]]:
    """Sample total Linux RSS for all processes in this command's process group."""
    rss = 0
    members = []
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            stat = (entry / "stat").read_text()
            tail = stat[stat.rindex(")") + 2:].split()
            if int(tail[2]) != group:
                continue
            status = (entry / "status").read_text()
            match = re.search(r"(?m)^VmRSS:\s+(\d+)\s+kB$", status)
            if match:
                rss += int(match.group(1)) * 1024
            members.append(int(entry.name))
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
    return rss, members


def stop_group(process: subprocess.Popen) -> None:
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        process.wait(timeout=5)
    except subprocess.TimeoutExpired:
        pass
    # Kill a surviving descendant even when the group's original leader exited.
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait(timeout=5)


class Recorder:
    def __init__(self, output: Path, project: Path, environment: dict, memory_mib: int):
        self.output = output
        self.project = project
        self.environment = environment
        self.memory_mib = memory_mib
        self.commands = []
        (output / "logs").mkdir()

    def run(self, label: str, argv: list[str], timeout_seconds: float) -> dict:
        number = len(self.commands)
        basename = f"{number:03d}-{re.sub(r'[^A-Za-z0-9_.-]', '_', label)}"
        stdout = self.output / "logs" / (basename + ".stdout")
        stderr = self.output / "logs" / (basename + ".stderr")
        samples = self.output / "logs" / (basename + ".resources.jsonl")
        entry = {"index": number, "label": label, "argv": argv, "shell_display": shlex.join(argv),
                 "cwd": str(self.project), "environment": self.environment, "started_utc": utc_now(),
                 "timeout_seconds": timeout_seconds, "rss_limit_mib": self.memory_mib,
                 "rss_sampling_seconds": 0.20, "status": "running"}
        self.commands.append(entry)
        write_json(self.output / "commands.json", self.commands)
        print(f"[{number:03d}] {label}", flush=True)
        started = time.monotonic()
        process = None
        reason = None
        peak_rss = 0
        try:
            with stdout.open("wb") as out, stderr.open("wb") as err, samples.open("w", encoding="utf-8") as resource_log:
                process = subprocess.Popen(argv, cwd=self.project, env=self.environment,
                                           stdout=out, stderr=err, stdin=subprocess.DEVNULL,
                                           start_new_session=True)
                entry["pid"] = process.pid
                while True:
                    elapsed = time.monotonic() - started
                    rss, members = process_group_rss(process.pid)
                    peak_rss = max(peak_rss, rss)
                    resource_log.write(json.dumps({"elapsed_seconds": elapsed, "rss_bytes": rss, "pids": members}) + "\n")
                    resource_log.flush()
                    if rss > self.memory_mib * 1024 * 1024:
                        reason = "rss_limit_exceeded"
                        stop_group(process)
                        break
                    if elapsed > timeout_seconds:
                        reason = "wall_clock_timeout"
                        stop_group(process)
                        break
                    if process.poll() is not None:
                        if any(pid != process.pid for pid in members):
                            reason = "unexpected_surviving_descendant"
                            stop_group(process)
                        break
                    time.sleep(0.20)
                entry["exit_code"] = process.wait()
        except BaseException as exc:
            reason = f"runner_exception: {type(exc).__name__}: {exc}"
            if process is not None:
                stop_group(process)
                entry["exit_code"] = process.returncode
            raise
        finally:
            entry.update({"finished_utc": utc_now(), "elapsed_seconds": time.monotonic() - started,
                          "peak_sampled_group_rss_bytes": peak_rss, "failure_reason": reason,
                          "status": "passed" if reason is None and entry.get("exit_code") == 0 else "failed"})
            for name, path in (("stdout", stdout), ("stderr", stderr), ("resources", samples)):
                if path.exists():
                    entry[name] = {"path": str(path.relative_to(self.output)), "bytes": path.stat().st_size,
                                   "sha256": file_digest(path)}
            write_json(self.output / "commands.json", self.commands)
        require(entry["status"] == "passed", f"Command failed: {label}: {reason or entry.get('exit_code')}")
        return entry

    def text(self, entry: dict, stream: str) -> str:
        return (self.output / entry[stream]["path"]).read_text(encoding="utf-8", errors="replace")


def validate_manifest(manifest: dict) -> None:
    require(manifest.get("schema_version") == 1, "Unsupported source manifest schema")
    require(isinstance(manifest.get("scope"), str) and manifest["scope"], "Manifest lacks result scope")
    require(isinstance(manifest.get("session_id"), str) and manifest["session_id"], "Manifest lacks session ID")
    sources = manifest.get("sources")
    require(isinstance(sources, list) and sources, "Source manifest contains no modules")
    modules = set()
    paths = set()
    for entry in sources:
        module = entry.get("module")
        require(isinstance(module, str) and NAME_RE.fullmatch(module) is not None, f"Invalid module: {module}")
        require(entry.get("path") == module.replace(".", "/") + ".lean", f"Module/path mismatch: {module}")
        require(module not in modules, f"Duplicate module: {module}")
        modules.add(module)
    require(manifest.get("contract_module") in modules, "Independent literal contract module is missing")
    for entry in sources + manifest.get("inputs", []):
        path = entry["path"]
        relative_path(path)
        require(path not in paths, f"Duplicate source/input path: {path}")
        paths.add(path)
        require(isinstance(entry.get("bytes"), int) and entry["bytes"] >= 0, f"Missing byte count: {path}")
        require(re.fullmatch(r"[0-9a-f]{64}", entry.get("sha256", "")) is not None, f"Missing SHA-256: {path}")
        require(re.fullmatch(r"[0-9a-f]{40}", entry.get("git_blob", "")) is not None, f"Missing Git blob binding: {path}")
    targets = manifest.get("axiom_targets")
    require(isinstance(targets, list) and targets and len(targets) == len(set(targets)), "Missing/duplicate axiom targets")
    require(all(isinstance(name, str) and NAME_RE.fullmatch(name) is not None for name in targets), "Invalid axiom target name")


def check_sources(root: Path, manifest: dict, destination: Path | None = None) -> list[dict]:
    result = []
    available = set()
    for entry in manifest["sources"] + manifest.get("inputs", []):
        path = source_path(root, entry["path"])
        data = path.read_bytes()
        actual = binding(data)
        require(all(actual[key] == entry[key] for key in actual), f"Source binding mismatch: {entry['path']}")
        row = {"path": entry["path"], **actual}
        if "module" in entry:
            row["source_audit"] = source_audit(data, entry["module"], available)
            available.add(entry["module"])
        if destination is not None:
            target = destination / relative_path(entry["path"])
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
        result.append(row)
    return result


def object_bindings(project: Path) -> list[dict]:
    return [{"path": str(path.relative_to(project)), "bytes": path.stat().st_size, "sha256": file_digest(path)}
            for path in sorted(project.rglob("*")) if path.is_file()
            and path.name.endswith((".olean", ".olean.private", ".olean.server", ".ilean", ".ir"))]


def parse_axioms(text: str, targets: list[str]) -> list[dict]:
    pattern = re.compile(r"'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]|'([^'\n]+)' does not depend on any axioms", re.MULTILINE)
    reports = {}
    for match in pattern.finditer(text):
        name = match.group(1) or match.group(3)
        require(name not in reports, f"Duplicate axiom report: {name}")
        axioms = [value.strip() for value in (match.group(2) or "").split(",") if value.strip()]
        require(set(axioms).issubset(ALLOWED_AXIOMS), f"Unapproved axiom for {name}: {axioms}")
        reports[name] = {"declaration": name, "axioms": axioms}
    require(set(reports) == set(targets),
            f"Axiom report set differs: missing={sorted(set(targets)-set(reports))}, extra={sorted(set(reports)-set(targets))}")
    require("sorryAx" not in text, "sorryAx occurred in axiom output")
    return [reports[name] for name in targets]


def write_evidence_index(output: Path) -> None:
    index = []
    for path in sorted(output.rglob("*")):
        if path.is_file() and path.name != "SHA256SUMS":
            index.append(f"{file_digest(path)}  {path.relative_to(output)}\n")
    (output / "SHA256SUMS").write_text("".join(index), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--source-root", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--toolchain", required=True, type=Path)
    parser.add_argument("--runtime-manifest", required=True, type=Path)
    parser.add_argument("--runtime-manifest-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path, help="New, nonexistent evidence directory")
    parser.add_argument("--memory-mib", type=int, default=3500)
    parser.add_argument("--compile-seconds", type=float, default=300)
    parser.add_argument("--kernel-seconds", type=float, default=300)
    args = parser.parse_args()
    require(args.memory_mib > 0 and args.compile_seconds > 0 and args.kernel_seconds > 0, "Nonpositive resource limit")
    output = args.output.resolve()
    require(not output.exists(), f"Refusing to overwrite evidence directory: {output}")
    output.mkdir(parents=True)
    project = output / "project"
    project.mkdir()
    (output / "tmp").mkdir()
    result = {"schema_version": 1, "status": "failed", "started_utc": utc_now(),
              "scope": None, "stock_checker_verdict": None, "upstream_publication": None,
              "source_manifest_sha256": args.manifest_sha256,
              "runtime_manifest_sha256": args.runtime_manifest_sha256,
              "memory_mib": args.memory_mib, "compile_seconds": args.compile_seconds,
              "kernel_seconds": args.kernel_seconds,
              "kernel_replay_semantics": "A separate leanchecker --verbose process checks each newly built module; this is not --fresh transitive replay.",
              "resource_limit_semantics": "Lean heap cap plus sampled total process-group RSS; wall-clock limit enforced by process-group termination."}
    recorder = None
    try:
        source_root = args.source_root.resolve(strict=True)
        toolchain = args.toolchain.resolve(strict=True)
        manifest, source_bytes = read_pinned_json(args.manifest, args.manifest_sha256)
        runtime, runtime_bytes = read_pinned_json(args.runtime_manifest, args.runtime_manifest_sha256)
        (output / "source-manifest.json").write_bytes(source_bytes)
        (output / "runtime-manifest.json").write_bytes(runtime_bytes)
        (output / "verify.py").write_bytes(Path(__file__).read_bytes())
        result["runner_sha256"] = file_digest(Path(__file__))
        validate_manifest(manifest)
        result.update({"scope": manifest["scope"], "session_id": manifest["session_id"],
                       "claim_commit": manifest.get("claim_commit"), "source_commit": manifest.get("source_commit"),
                       "source_root": str(source_root), "toolchain_root": str(toolchain)})
        result["runtime_before"] = check_runtime(toolchain, runtime)
        result["sources_before"] = check_sources(source_root, manifest, project)
        write_json(output / "result.json", result)
        environment = {"PATH": str(toolchain / "bin") + ":/usr/bin:/bin", "LEAN_PATH": str(project),
                       "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(output / "tmp"),
                       "LEAN_NUM_THREADS": "1", "MALLOC_ARENA_MAX": "1"}
        recorder = Recorder(output, project, environment, args.memory_mib)
        lean = str(toolchain / "bin/lean")
        checker = str(toolchain / "bin/leanchecker")
        version_entry = recorder.run("compiler-version", [lean, "--version"], 30)
        version = recorder.text(version_entry, "stdout").strip()
        require("version 4.33.1," in version and f"commit {COMPILER_COMMIT}" in version, f"Wrong compiler: {version}")
        require(not recorder.text(version_entry, "stderr"), "Compiler version produced stderr")
        result["compiler_version"] = version
        strict = [lean, "--trust=0", "-j1", "-DElab.async=false", "-DwarningAsError=true", f"-M{args.memory_mib}"]
        for entry in manifest["sources"]:
            module = entry["module"]
            obj = str(Path(entry["path"]).with_suffix(".olean"))
            command = recorder.run("compile-" + module, strict + ["-o", obj, entry["path"]], args.compile_seconds)
            require((project / obj).is_file(), f"No object produced for {module}")
            require(not recorder.text(command, "stdout") and not recorder.text(command, "stderr"),
                    f"Source compilation produced unexpected diagnostics for {module}")
            replay = recorder.run("kernel-" + module, [checker, "--verbose", module], args.kernel_seconds)
            require("replaying " + module in recorder.text(replay, "stdout"), f"Missing kernel replay confirmation for {module}")
            require(not recorder.text(replay, "stderr"), f"Kernel replay produced stderr for {module}")
        audit_name = "VerificationAxiomAudit"
        require(audit_name not in {entry["module"] for entry in manifest["sources"]}, "Reserved audit module name used")
        audit = "".join(f"import {entry['module']}\n" for entry in manifest["sources"])
        audit += "\n" + "".join(f"#print axioms {name}\n" for name in manifest["axiom_targets"])
        audit_path = project / (audit_name + ".lean")
        audit_path.write_text(audit, encoding="utf-8")
        result["axiom_audit_source"] = {"path": str(audit_path.relative_to(project)), **binding(audit_path.read_bytes())}
        command = recorder.run("compile-axiom-audit", strict + ["-o", audit_name + ".olean", audit_name + ".lean"], args.compile_seconds)
        require(not recorder.text(command, "stderr"), "Axiom audit produced stderr")
        result["axiom_reports"] = parse_axioms(recorder.text(command, "stdout"), manifest["axiom_targets"])
        replay = recorder.run("kernel-axiom-audit", [checker, "--verbose", audit_name], args.kernel_seconds)
        require("replaying " + audit_name in recorder.text(replay, "stdout"), "Missing axiom-audit replay confirmation")
        require(not recorder.text(replay, "stderr"), "Axiom-audit kernel replay produced stderr")
        result["sources_after"] = check_sources(source_root, manifest)
        result["snapshot_sources_after"] = check_sources(project, manifest)
        result["runtime_after"] = check_runtime(toolchain, runtime)
        require(file_digest(args.manifest) == args.manifest_sha256, "Source manifest changed during verification")
        require(file_digest(args.runtime_manifest) == args.runtime_manifest_sha256, "Runtime manifest changed during verification")
        require(file_digest(Path(__file__)) == result["runner_sha256"], "Verification runner changed during verification")
        result["status"] = "passed"
    except BaseException as exc:
        result["status"] = "failed"
        result["failure"] = {"type": type(exc).__name__, "message": str(exc)}
    finally:
        result["finished_utc"] = utc_now()
        result["objects"] = object_bindings(project)
        if recorder is not None:
            result["commands_total"] = len(recorder.commands)
            result["commands_passed"] = sum(command["status"] == "passed" for command in recorder.commands)
        write_json(output / "result.json", result)
        write_evidence_index(output)
        print(json.dumps({"status": result["status"], "receipt": str(output / "result.json"), "failure": result.get("failure")}), flush=True)
    return 0 if result["status"] == "passed" else 1


def interrupted(signum: int, _frame: object) -> None:
    raise InterruptedError(f"Received signal {signum}")


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, interrupted)
    sys.exit(main())
