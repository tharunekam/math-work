#!/usr/bin/env python3
"""Stage and kernel-check hash-pinned Lean modules with their declared imports."""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import threading
import time
from datetime import datetime, timezone

try:
    import resource
except ImportError:
    resource = None


TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
MATHLIB_LOCK_SHA256 = "1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
OUTPUT_LOCK = threading.Lock()
MAX_STDOUT_CHARS = 16000
MAX_RECORD_CHARS = 24000
NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
PRINT_AXIOMS = re.compile(r"^[ \t]*#print[ \t]+axioms[ \t]+(" + NAME + r")[ \t]*$", re.M)
AXIOM_REPORT = re.compile(
    r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)
LEAN_FLAGS = [
    "-j1",
    "-DautoImplicit=false",
    "-DwarningAsError=true",
    "-DmaxRecDepth=8192",
    "-DmaxHeartbeats=4000000",
    "-Dexponentiation.threshold=1024",
]


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def write_json(path: Path, value: object) -> None:
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


def within(base: Path, candidate: str) -> Path:
    resolved = (base / candidate).resolve()
    if not resolved.is_relative_to(base.resolve()):
        raise ValueError(f"Source path escapes its declared root: {candidate}")
    return resolved


def lean_code(text: str) -> str:
    """Mask nested Lean comments and string contents while retaining newlines."""
    result = list(text)
    position = 0
    depth = 0
    quoted = False
    while position < len(text):
        pair = text[position:position + 2]
        if depth:
            if pair == "/-":
                depth += 1
                result[position:position + 2] = [" ", " "]
                position += 2
                continue
            if pair == "-/":
                depth -= 1
                result[position:position + 2] = [" ", " "]
                position += 2
                continue
            if text[position] != "\n":
                result[position] = " "
            position += 1
            continue
        if quoted:
            if text[position] == "\\" and position + 1 < len(text):
                result[position] = " "
                result[position + 1] = "\n" if text[position + 1] == "\n" else " "
                position += 2
                continue
            if text[position] == '"':
                quoted = False
            if text[position] != "\n":
                result[position] = " "
            position += 1
            continue
        if pair == "/-":
            depth = 1
            result[position:position + 2] = [" ", " "]
            position += 2
        elif pair == "--":
            end = text.find("\n", position)
            if end < 0:
                end = len(text)
            result[position:end] = [" "] * (end - position)
            position = end
        elif text[position] == '"':
            quoted = True
            result[position] = " "
            position += 1
        else:
            position += 1
    if depth or quoted:
        raise ValueError("Unterminated Lean comment or string")
    return "".join(result)


def source_metadata(data: bytes, allowed_quoted_imports: tuple[str, ...] = ()) -> dict:
    code = lean_code(data.decode("utf-8"))
    forbidden = re.findall(r"\b(?:sorry|admit|sorryAx|axiom)\b", code)
    if forbidden:
        raise ValueError(f"Unapproved proof tokens: {sorted(set(forbidden))}")
    if re.search(r"\bset_option\s+(?:autoImplicit\s+true|warningAsError\s+false)\b", code):
        raise ValueError("Source disables a required strict elaboration option")
    imports = []
    for line in code.splitlines():
        match = re.fullmatch(r"\s*(?:(?:public|meta)\s+)*import\s+(?:all\s+)?(.+?)\s*", line)
        if match:
            for name in match.group(1).split():
                if name not in allowed_quoted_imports and not re.fullmatch(NAME, name):
                    raise ValueError(f"Unsupported import syntax: {line.strip()}")
                imports.append(name)
    return {"imports": imports, "expected_declarations": PRINT_AXIOMS.findall(code)}


def audit_stdout(stdout: str, expected: list[str]) -> tuple[dict, list[str]]:
    reports = list(AXIOM_REPORT.finditer(stdout))
    names = [report.group(1) for report in reports]
    failures = []
    if names != expected:
        failures.append(f"Axiom reports differ from source manifest: {names!r} != {expected!r}")
    axioms = {}
    for report in reports:
        used = [name.strip() for name in (report.group(2) or "").split(",") if name.strip()]
        axioms[report.group(1)] = used
        rejected = set(used) - ALLOWED_AXIOMS
        if rejected:
            failures.append(f"{report.group(1)} uses unapproved axioms: {sorted(rejected)}")
    residual = AXIOM_REPORT.sub("", stdout).strip()
    if residual:
        failures.append("Compiler emitted output outside the expected axiom reports")
    return axioms, failures


def emit_text(text: str) -> None:
    with OUTPUT_LOCK:
        print(text, flush=True)


def emit_record(marker: str, payload: dict) -> None:
    encoded = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    if len(encoded) <= MAX_RECORD_CHARS:
        emit_text("\n" + marker + " " + encoded)
        return
    chunks = [
        encoded[start:start + MAX_RECORD_CHARS]
        for start in range(0, len(encoded), MAX_RECORD_CHARS)
    ]
    checksum = sha256(encoded.encode("utf-8"))
    for index, chunk in enumerate(chunks):
        part = {
            "part": index, "parts": len(chunks),
            "payload_sha256": checksum, "payload": chunk,
        }
        emit_text("\n" + marker + "_PART " + json.dumps(part, ensure_ascii=False, separators=(",", ":")))


def child_usage():
    if resource is None:
        return None
    return resource.getrusage(resource.RUSAGE_CHILDREN)


def run_command(command: list[str], cwd: Path, env: dict, stdout_path: Path) -> dict:
    started = utc_now()
    before = child_usage()
    monotonic_start = time.monotonic()
    emit_text("+ " + " ".join(command))
    usage = None
    with stdout_path.open("wb") as output:
        process = subprocess.Popen(
            command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
        )
        assert process.stdout is not None
        for chunk in iter(lambda: process.stdout.read1(65536), b""):
            output.write(chunk)
            output.flush()
            with OUTPUT_LOCK:
                sys.stdout.buffer.write(chunk)
                sys.stdout.buffer.flush()
        if hasattr(os, "wait4"):
            _, status, usage = os.wait4(process.pid, 0)
            exit_code = os.waitstatus_to_exitcode(status)
            process.returncode = exit_code
        else:
            exit_code = process.wait()
    result = {
        "command": command,
        "cwd": str(cwd),
        "started_at": started,
        "finished_at": utc_now(),
        "elapsed_seconds": round(time.monotonic() - monotonic_start, 6),
        "stdout_path": str(stdout_path),
        "stdout_sha256": sha256(stdout_path.read_bytes()),
        "exit_code": exit_code,
    }
    if usage is not None:
        result["child_user_seconds"] = usage.ru_utime
        result["child_system_seconds"] = usage.ru_stime
        result["child_peak_rss"] = usage.ru_maxrss
        result["child_peak_rss_unit"] = "bytes" if sys.platform == "darwin" else "KiB"
        result["resource_usage_scope"] = "Per-command child usage returned by os.wait4"
    else:
        after = child_usage()
        if before is not None and after is not None:
            result["children_user_seconds_delta"] = after.ru_utime - before.ru_utime
            result["children_system_seconds_delta"] = after.ru_stime - before.ru_stime
            result["children_peak_rss_after"] = after.ru_maxrss
            result["children_peak_rss_unit"] = "bytes" if sys.platform == "darwin" else "KiB"
            result["resource_usage_scope"] = (
                "Process-wide child snapshots include overlapping launches"
            )
    return result


def load_sources(manifest: dict, manifest_path: Path, evidence: Path) -> list[dict]:
    if manifest.get("schema_version") != 1:
        raise ValueError("Unsupported manifest schema")
    if manifest.get("toolchain") != TOOLCHAIN or manifest.get("compiler_commit") != COMPILER_COMMIT:
        raise ValueError("Manifest does not select the required exact compiler")
    if set(manifest.get("allowed_axioms", [])) != ALLOWED_AXIOMS:
        raise ValueError("Manifest axiom policy differs from the fixed checker policy")
    generated_root = manifest.get("generated_root")
    generated = (manifest_path.parent / generated_root).resolve() if generated_root else None
    sources = []
    seen = set()
    for row in manifest["modules"]:
        module = row["module"]
        if not re.fullmatch(r"W868Draft(?:\.[A-Za-z_][A-Za-z0-9_]*)+", module):
            raise ValueError(f"Unsupported module name: {module}")
        if module in seen:
            raise ValueError(f"Duplicate module entry: {module}")
        seen.add(module)
        if ("repository_path" in row) == ("source_path" in row):
            raise ValueError(f"{module} must have exactly one source path field")
        if "repository_path" in row:
            source_path = within(evidence, row["repository_path"])
        else:
            if generated is None:
                raise ValueError(f"{module} needs a declared generated_root")
            source_path = within(generated, row["source_path"])
        data = source_path.read_bytes()
        if sha256(data) != row["sha256"]:
            raise ValueError(f"Source hash mismatch for {module}")
        if not re.fullmatch(r"[0-9a-f]{40}", row["source_commit"]):
            raise ValueError(f"Missing immutable evidence commit for {module}")
        metadata = source_metadata(data)
        if metadata["expected_declarations"] != row["expected_declarations"]:
            raise ValueError(f"Source axiom-print names differ for {module}")
        sources.append({
            **row, **metadata, "resolved_source_path": source_path, "data": data
        })
    allowed_roots = {"Init", "Std", "Lean"}
    if "mathlib" in manifest:
        mathlib = manifest["mathlib"]
        if (
            mathlib["repository_url"] != MATHLIB_URL
            or mathlib["revision"] != MATHLIB_COMMIT
            or mathlib["lake_manifest_sha256"] != MATHLIB_LOCK_SHA256
        ):
            raise ValueError("Mathlib identity differs from the pinned upstream environment")
        actual_roots = {
            name for source in sources for name in source["imports"]
            if name == "Mathlib" or name.startswith("Mathlib.")
        }
        if set(mathlib["cache_roots"]) != actual_roots or not actual_roots:
            raise ValueError("Mathlib cache roots differ from the selected source imports")
        allowed_roots.add("Mathlib")
    modules = {source["module"] for source in sources}
    for source in sources:
        dependencies = []
        for imported in source["imports"]:
            if imported in modules:
                dependencies.append(imported)
            elif imported.split(".")[0] not in allowed_roots:
                raise ValueError(f"Unstaged or undeclared import in {source['module']}: {imported}")
        source["dependencies"] = list(dict.fromkeys(dependencies))
    ordered = []
    completed = set()
    remaining = list(sources)
    while remaining:
        ready = [source for source in remaining if set(source["dependencies"]) <= completed]
        if not ready:
            raise ValueError("Module imports contain a dependency cycle")
        for source in ready:
            ordered.append(source)
            completed.add(source["module"])
            remaining.remove(source)
    if not ordered:
        raise ValueError("Manifest contains no modules")
    return ordered


def check_module(source: dict, workdir: Path, receipts: Path, environment: dict,
                 run_info: dict, blocked: list[str]) -> dict:
    module = source["module"]
    stem = module.replace(".", "-")
    receipt_path = receipts / f"{stem}.json"
    object_root = workdir / ".lake/build/lib/lean"
    object_path = object_root / Path(*module.split(".")).with_suffix(".olean")
    object_path.parent.mkdir(parents=True, exist_ok=True)
    command = [
        "lake", "env", "lean", *LEAN_FLAGS,
        "-o", str(object_path.relative_to(workdir)), source["staged_relative_path"],
    ]
    stdout_path = receipts / f"{stem}.stdout"
    result = {
        "schema_version": 1,
        "module": module,
        "source": {
            key: source[key] for key in ("repository_path", "source_path", "sha256", "source_commit")
            if key in source
        },
        "staged_source": source["staged_relative_path"],
        "git_head": run_info["git_head"],
        "compiler": run_info["compiler"],
        "platform": run_info["platform"],
        "dependencies": source["dependencies"],
        "expected_declarations": source["expected_declarations"],
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "axioms": {},
        "passed": False,
        "source_identical": False,
        "status": "BLOCKED" if blocked else "RUNNING",
        "failures": [f"Dependency did not pass: {dependency}" for dependency in blocked],
        "exit_code": None,
        "command": [],
        "planned_command": command,
        "cwd": str(workdir),
        "stdout_path": None,
    }
    if run_info["mathlib_used"]:
        result["mathlib_revision"] = MATHLIB_COMMIT
        result["mathlib_lock_sha256"] = MATHLIB_LOCK_SHA256
        result["mathlib_preflight_sha256"] = run_info["mathlib_preflight_sha256"]
    write_json(receipt_path, result)
    if blocked:
        return result
    try:
        result["command"] = command
        result["stdout_path"] = str(stdout_path)
        write_json(receipt_path, result)
        execution = run_command(command, workdir, environment, stdout_path)
        result.update(execution)
        stdout = stdout_path.read_text(encoding="utf-8", errors="replace")
        axioms, failures = audit_stdout(stdout, source["expected_declarations"])
        result["axioms"] = axioms
        result["failures"].extend(failures)
        if result["exit_code"] != 0:
            result["failures"].append(f"Compiler exited with status {result['exit_code']}")
        source_identical = (
            sha256(source["staged_path"].read_bytes()) == source["sha256"]
            and sha256(source["resolved_source_path"].read_bytes()) == source["sha256"]
        )
        result["source_identical"] = source_identical
        if not source_identical:
            result["failures"].append("Source bytes changed during checking")
        result["compiled_artifacts"] = []
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
            artifact = object_path.with_suffix(suffix)
            if artifact.exists():
                result["compiled_artifacts"].append({
                    "path": str(artifact), "sha256": sha256(artifact.read_bytes()),
                    "bytes": artifact.stat().st_size,
                })
        if not object_path.is_file():
            result["failures"].append("Compiler produced no public module object")
    except Exception as error:
        result["failures"].append(f"Checker exception {type(error).__name__}: {error}")
    if stdout_path.exists():
        data = stdout_path.read_bytes()
        text = data.decode("utf-8", errors="replace")
        result["stdout_sha256"] = sha256(data)
        result["stdout_text"] = text[:MAX_STDOUT_CHARS]
        result["stdout_text_complete"] = len(text) <= MAX_STDOUT_CHARS
        result["stdout_bytes"] = len(data)
    result["passed"] = not result["failures"]
    result["status"] = "PASSED" if result["passed"] else "FAILED"
    write_json(receipt_path, result)
    return result


def prepare_mathlib(config: dict, workdir: Path, receipts: Path, environment: dict) -> dict:
    records = []
    receipt_path = receipts / "mathlib-preflight.json"
    result = {
        "repository_url": MATHLIB_URL, "revision": MATHLIB_COMMIT,
        "lake_manifest_sha256": MATHLIB_LOCK_SHA256,
        "status": "RUNNING", "commands": records, "packages": {},
    }

    def required_command(label: str, command: list[str]) -> str:
        path = receipts / ("mathlib-" + label + ".stdout")
        execution = run_command(command, workdir, environment, path)
        records.append(execution)
        write_json(receipt_path, result)
        if execution["exit_code"] != 0:
            raise RuntimeError(f"Mathlib preflight failed at {label}; see {path}")
        return path.read_text(encoding="utf-8", errors="replace").strip()

    write_json(receipt_path, result)
    try:
        required_command("init", ["git", "init", "--quiet", "."])
        required_command("origin", ["git", "remote", "add", "origin", MATHLIB_URL])
        required_command("fetch", ["git", "fetch", "--depth=1", "origin", MATHLIB_COMMIT])
        required_command("checkout", ["git", "checkout", "--quiet", "--detach", "FETCH_HEAD"])
        actual_head = required_command("head", ["git", "rev-parse", "HEAD"])
        if actual_head != MATHLIB_COMMIT:
            raise ValueError("Mathlib checkout commit does not match the manifest")
        files = {
            "lean-toolchain": config["lean_toolchain_sha256"],
            "lakefile.lean": config["lakefile_sha256"],
            "lake-manifest.json": config["lake_manifest_sha256"],
        }
        for filename, expected in files.items():
            if sha256((workdir / filename).read_bytes()) != expected:
                raise ValueError(f"Pinned Mathlib file hash mismatch: {filename}")
        lock_path = workdir / "lake-manifest.json"
        lock = json.loads(lock_path.read_bytes())
        expected_packages = [
            {"name": entry["name"], "url": entry["url"], "revision": entry["rev"]}
            for entry in lock["packages"]
        ]
        if expected_packages != config["packages"]:
            raise ValueError("Mathlib package provenance differs from its official lock")
        required_command("cache", ["lake", "exe", "cache", "get", *config["cache_roots"]])
        for entry in expected_packages:
            name = entry["name"]
            directory = workdir / lock["packagesDir"] / name
            actual = required_command(
                "package-" + name, ["git", "-C", str(directory), "rev-parse", "HEAD"]
            )
            if actual != entry["revision"]:
                raise ValueError(f"{name} checkout differs from the official Mathlib lock")
            result["packages"][name] = actual
        for filename, expected in files.items():
            if sha256((workdir / filename).read_bytes()) != expected:
                raise ValueError(f"Mathlib configuration changed during preparation: {filename}")
        root_objects = {}
        for module in config["cache_roots"]:
            path = workdir / ".lake/build/lib/lean" / Path(*module.split(".")).with_suffix(".olean")
            if not path.is_file():
                raise FileNotFoundError(f"Missing pinned Mathlib object for {module}")
            root_objects[module] = {"sha256": sha256(path.read_bytes()), "bytes": path.stat().st_size}
        result["cache_roots"] = config["cache_roots"]
        result["root_objects"] = root_objects
        result["status"] = "PASSED"
    except Exception as error:
        result["status"] = "FAILED"
        result["error"] = str(error)
        write_json(receipt_path, result)
        raise
    write_json(receipt_path, result)
    emit_record("W868_MATHLIB_PREFLIGHT", {
        "receipt_sha256": sha256(receipt_path.read_bytes()),
        "receipt_json": receipt_path.read_text(encoding="utf-8"),
    })
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--workdir", type=Path, required=True)
    parser.add_argument("--receipts", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--jobs", type=int, choices=range(1, 5), default=1)
    args = parser.parse_args()
    evidence = args.evidence.resolve()
    workdir = args.workdir.resolve()
    receipts = args.receipts.resolve()
    manifest_path = args.manifest.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    if any(receipts.iterdir()):
        raise ValueError("Use a fresh receipt directory to preserve earlier attempts")
    manifest_bytes = manifest_path.read_bytes()
    manifest = json.loads(manifest_bytes)
    (receipts / "input-manifest.json").write_bytes(manifest_bytes)
    sources = load_sources(manifest, manifest_path, evidence)
    workdir.mkdir(parents=True, exist_ok=True)
    if any(workdir.iterdir()):
        raise ValueError("Use a fresh project directory to exclude stale compiled objects")
    object_root = workdir / ".lake/build/lib/lean"
    environment = os.environ.copy()
    environment.pop("LEAN_SRC_PATH", None)
    environment["LEAN_PATH"] = str(object_root)
    environment["ELAN_TOOLCHAIN"] = TOOLCHAIN
    mathlib_config = manifest.get("mathlib")
    mathlib_preflight = None
    if mathlib_config is not None:
        mathlib_preflight = prepare_mathlib(mathlib_config, workdir, receipts, environment)
    else:
        (workdir / "lean-toolchain").write_text(TOOLCHAIN + "\n", encoding="utf-8")
        (workdir / "lakefile.lean").write_text(
            "import Lake\nopen Lake DSL\n\n"
            "package w868_core_checks where\n"
            "  leanOptions := #[\n"
            "    \u27e8\x60autoImplicit, false\u27e9,\n"
            "    \u27e8\x60warningAsError, true\u27e9]\n\n"
            "lean_lib W868Draft\n",
            encoding="utf-8",
        )
    object_root.mkdir(parents=True, exist_ok=True)
    for source in sources:
        relative = Path(*source["module"].split(".")).with_suffix(".lean")
        staged = workdir / relative
        staged.parent.mkdir(parents=True, exist_ok=True)
        staged.write_bytes(source["data"])
        source["staged_path"] = staged
        source["staged_relative_path"] = str(relative)
    git_result = run_command(
        ["git", "rev-parse", "HEAD"], evidence, environment, receipts / "git-head.stdout"
    )
    if git_result["exit_code"] != 0:
        raise RuntimeError("Cannot identify the evidence checkout commit")
    git_head = (receipts / "git-head.stdout").read_text(encoding="utf-8").strip()
    if not re.fullmatch(r"[0-9a-f]{40}", git_head):
        raise RuntimeError("Invalid evidence checkout commit")
    version_result = run_command(
        ["lake", "env", "lean", "--version"], workdir, environment, receipts / "lean-version.stdout"
    )
    hash_result = run_command(
        ["lake", "env", "lean", "--githash"], workdir, environment, receipts / "lean-githash.stdout"
    )
    version = (receipts / "lean-version.stdout").read_text(encoding="utf-8").strip()
    compiler_hash = (receipts / "lean-githash.stdout").read_text(encoding="utf-8").strip()
    compiler = {"version": version, "commit": compiler_hash, "toolchain": TOOLCHAIN}
    run_info = {
        "schema_version": 1,
        "git_head": git_head,
        "driver_sha256": sha256(Path(__file__).read_bytes()),
        "manifest_sha256": sha256(manifest_bytes),
        "compiler": compiler,
        "platform": {
            "system": platform.system(), "release": platform.release(),
            "machine": platform.machine(), "python": platform.python_version(),
        },
        "mathlib_used": mathlib_config is not None,
        "mathlib_preflight_sha256": (
            sha256((receipts / "mathlib-preflight.json").read_bytes()) if mathlib_preflight else None
        ),
        "parallel_jobs": args.jobs,
        "environment_overrides": {"LEAN_PATH": str(object_root), "ELAN_TOOLCHAIN": TOOLCHAIN},
        "preflight_commands": [git_result, version_result, hash_result],
        "lakefile_sha256": sha256((workdir / "lakefile.lean").read_bytes()),
        "toolchain_file_sha256": sha256((workdir / "lean-toolchain").read_bytes()),
    }
    write_json(receipts / "run.json", run_info)
    if (
        version_result["exit_code"] != 0 or hash_result["exit_code"] != 0
        or not re.search(r"\bversion 4\.33\.1(?:,|\s|\))", version)
        or compiler_hash != COMPILER_COMMIT
    ):
        raise RuntimeError("Compiler identity does not match the pinned Lean release")
    staged_manifest = {
        **manifest,
        "git_head": git_head,
        "module_order": [source["module"] for source in sources],
        "staged_sources": [{
            key: value for key, value in source.items()
            if key not in {"data", "resolved_source_path", "staged_path"}
        } for source in sources],
    }
    write_json(receipts / "staged-manifest.json", staged_manifest)
    results = {}
    priority = {row["module"]: index for index, row in enumerate(manifest["modules"])}
    pending = sorted(sources, key=lambda source: priority[source["module"]])
    running = {}

    def update_summary() -> dict:
        summary = {
            **run_info,
            "passed": len(results) == len(sources) and all(item["passed"] for item in results.values()),
            "expected_modules": len(sources),
            "completed_modules": len(results),
            "passed_modules": sum(item["passed"] for item in results.values()),
            "expected_axiom_reports": sum(len(item["expected_declarations"]) for item in sources),
            "running_modules": [source["module"] for source in running.values()],
            "modules": [{
                "module": source["module"],
                "status": results[source["module"]]["status"],
                "passed": results[source["module"]]["passed"],
                "receipt": str(receipts / (source["module"].replace(".", "-") + ".json")),
            } for source in sources if source["module"] in results],
        }
        write_json(receipts / "summary.json", summary)
        return summary

    def record_result(result: dict) -> None:
        module = result["module"]
        results[module] = result
        receipt_path = receipts / (module.replace(".", "-") + ".json")
        emit_text(f"{module}: {result['status']}")
        emit_record("W868_MODULE_RECEIPT", {
            "module": module, "receipt_sha256": sha256(receipt_path.read_bytes()),
            "receipt_json": receipt_path.read_text(encoding="utf-8"),
        })
        update_summary()

    update_summary()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            progressed = False
            for source in list(pending):
                dependencies = source["dependencies"]
                if not all(dependency in results for dependency in dependencies):
                    continue
                blocked = [dependency for dependency in dependencies if not results[dependency]["passed"]]
                if blocked:
                    record_result(check_module(source, workdir, receipts, environment, run_info, blocked))
                    pending.remove(source)
                    progressed = True
                elif len(running) < args.jobs:
                    future = pool.submit(
                        check_module, source, workdir, receipts, environment, run_info, []
                    )
                    running[future] = source
                    pending.remove(source)
                    progressed = True
            if not running:
                if pending and not progressed:
                    raise RuntimeError("No runnable module remains in the validated dependency graph")
                continue
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in sorted(completed, key=lambda item: priority[running[item]["module"]]):
                running.pop(future)
                record_result(future.result())
    summary = update_summary()
    emit_record("W868_FINAL_SUMMARY", {
        "summary_sha256": sha256((receipts / "summary.json").read_bytes()),
        "summary_json": (receipts / "summary.json").read_text(encoding="utf-8"),
    })
    return 0 if summary["passed"] else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (OSError, ValueError, RuntimeError, KeyError) as error:
        print(f"Checker setup failed: {error}", file=sys.stderr)
        raise SystemExit(1)
