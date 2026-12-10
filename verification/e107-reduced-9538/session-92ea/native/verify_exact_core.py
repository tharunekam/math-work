#!/usr/bin/env python3
"""Serial stock Lean replay of source-bound, isolated E107 finite certificates.

This does not verify the canonical registered target or its semantic bridge.
No shell or environment file is executed. Sources are copied to a fresh build
directory; core-input remains read-only. Run in the runtime holder's namespace.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import sys
import time

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parent.parent
VERSION = "4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
ARCHIVE = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
SOURCE_BINDING_SHA256 = "01821adfc7b75496cf25e0967f1034ba12898284125ee39cb8bc8aedf6743f44"
EXTERNAL_CORE_SHA256 = "f1780ce76b1fbbd40a8c4d792c70323fb39d6d880189cff8f959e078ac54a275"
BINARY_HASHES = {
    "lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ["ExactCore", *[f"ExactRange{i}" for i in range(1, 5)]]
SCOPE = "isolated_source_bound_numeric_replay_not_canonical_acceptance"


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def stamp() -> str:
    return datetime.now(timezone.utc).isoformat()


def record(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def artifacts(directory: Path, module: str) -> dict:
    names = [f"{module}{suffix}" for suffix in
             (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")]
    return {n: {"path": str(directory / n), "bytes": (directory / n).stat().st_size,
                "sha256": digest(directory / n)}
            for n in names if (directory / n).is_file()}


def command(argv: list[str], cwd: Path, env: dict, folder: Path,
            label: str, timeout: float) -> dict:
    """Fork/exec and reap exactly this process with wait4 (Linux RSS is KiB)."""
    folder.mkdir(parents=True, exist_ok=True)
    log = folder / (label + ".log")
    started = stamp()
    began = time.monotonic()
    fd = os.open(log, os.O_WRONLY | os.O_CREAT | os.O_EXCL, 0o600)
    pid = os.fork()
    if pid == 0:
        try:
            os.setsid()
            os.chdir(cwd)
            os.dup2(fd, 1)
            os.dup2(fd, 2)
            os.close(fd)
            os.execve(argv[0], argv, env)
        except BaseException as exc:
            os.write(2, (f"exec failed: {type(exc).__name__}: {exc}\n").encode())
            os._exit(127)
    os.close(fd)
    timed_out = False
    interrupted = False
    terminate_at = None
    while True:
        try:
            got, status, usage = os.wait4(pid, os.WNOHANG)
            if got:
                break
            elapsed = time.monotonic() - began
            if elapsed >= timeout and terminate_at is None:
                timed_out = True
                terminate_at = time.monotonic()
                try:
                    os.killpg(pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
            if terminate_at is not None and time.monotonic() - terminate_at >= 2:
                try:
                    os.killpg(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            time.sleep(0.1)
        except KeyboardInterrupt:
            interrupted = True
            terminate_at = time.monotonic() - 2
            try:
                os.killpg(pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
    result = {
        "command": argv, "cwd": str(cwd), "started_utc": started,
        "finished_utc": stamp(), "wall_seconds": time.monotonic() - began,
        "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
        "peak_rss_kib": usage.ru_maxrss, "exit_code": os.waitstatus_to_exitcode(status),
        "timeout_seconds": timeout, "timed_out": timed_out, "interrupted": interrupted,
        "log": str(log), "log_sha256": digest(log),
        "rss_note": "Linux wait4 process peak RSS; not a total machine memory limit.",
    }
    record(folder / (label + ".json"), result)
    return result


def succeeded(result: dict) -> bool:
    return (result["exit_code"] == 0 and not result["timed_out"]
            and not result["interrupted"])


def axioms(log: Path, theorem: str) -> list[str]:
    text = log.read_text(errors="replace")
    prefix = "'" + re.escape(theorem) + "' "
    reports = re.findall(prefix +
                         r"(does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                         text)
    require(len(reports) == 1, f"Expected exactly one axiom report for {theorem}; got {len(reports)}")
    values = [x.strip() for x in reports[0][1].split(",") if x.strip()]
    require(len(values) == len(set(values)), "Duplicate axiom names in report")
    require(set(values) <= ALLOWED_AXIOMS, f"Unexpected axioms: {sorted(set(values) - ALLOWED_AXIOMS)}")
    return sorted(values)


def run(args: argparse.Namespace, summary: dict, run_dir: Path) -> None:
    source = args.source_dir.resolve()
    toolchain = args.toolchain.resolve()
    binding_path = source / "source-binding.json"
    require(digest(binding_path) == SOURCE_BINDING_SHA256, "Source-binding manifest differs from the audited snapshot")
    binding = json.loads(binding_path.read_text())
    ready = json.loads((toolchain / "READY.json").read_text())
    release = json.loads((toolchain / "release.json").read_text())
    require(ready["sha256"] == ARCHIVE, "READY archive digest is not the pinned release")
    require(release["archive_sha256"] == ARCHIVE and release["lean_commit"] == COMMIT,
            "Runtime release identity differs from the pinned release")
    binaries = {}
    for name, expected in BINARY_HASHES.items():
        p = toolchain / "bin" / name
        actual = digest(p)
        require(actual == expected, f"Unexpected {name} binary hash")
        require(release["files"][f"bin/{name}"]["sha256"] == actual,
                f"Release metadata differs for {name}")
        binaries[name] = {"path": str(p), "sha256": actual}
    source_hashes = {}
    for module in MODULES:
        p = source / (module + ".lean")
        expected = binding["files"][p.name]
        require(p.stat().st_size == expected["bytes"] and digest(p) == expected["sha256"],
                f"Source binding failed: {p.name}")
        source_hashes[p.name] = expected["sha256"]
    build = args.build_dir.resolve() if args.build_dir else run_dir / "build"
    if "compile" in args.phases:
        require(not build.exists() or not any(build.iterdir()), "Compile build directory must be empty")
        build.mkdir(parents=True, exist_ok=True)
        for module in MODULES:
            p = source / (module + ".lean")
            (build / p.name).write_bytes(p.read_bytes())
    else:
        require(build.is_dir(), "Kernel-only phase needs --build-dir with existing objects")
    dependency_dirs = [p.resolve() for p in (args.dependency_dir or [source])]
    paths = [build, *[p for p in dependency_dirs if p != build]]
    env = dict(os.environ)
    env["LEAN_SYSROOT"] = str(toolchain)
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    env["PATH"] = str(toolchain / "bin") + os.pathsep + env.get("PATH", "")
    ld = [str(toolchain / "lib" / "lean"), str(toolchain / "lib")]
    if env.get("LD_LIBRARY_PATH"):
        ld.append(env["LD_LIBRARY_PATH"])
    env["LD_LIBRARY_PATH"] = os.pathsep.join(ld)
    summary.update({
        "source_binding": {"path": str(binding_path), "sha256": digest(binding_path)},
        "source_hashes": source_hashes, "binaries": binaries,
        "build_dir": str(build), "dependency_dirs": list(map(str, dependency_dirs)),
        "lean_sysroot": str(toolchain), "lean_path": env["LEAN_PATH"],
        "runtime_retained_page_bytes": ready.get("retained_page_bytes"),
        "runtime_holder_pid": ready.get("pid"), "archive_sha256": ARCHIVE,
        "lean_commit": COMMIT, "memory_mb": args.memory_mb,
        "memory_note": "Lean -M limit is per process; runtime retained pages are recorded separately.",
    })
    record(run_dir / "summary.json", summary)
    version = command([binaries["lean"]["path"], "--version"], build, env,
                      run_dir, "version", min(args.timeout, 60))
    require(succeeded(version), "Pinned Lean --version failed")
    version_text = Path(version["log"]).read_text(errors="replace").strip()
    require(re.search(r"\bversion 4\.33\.1\b", version_text) is not None,
            "Lean version output does not name 4.33.1")
    require(COMMIT in version_text, "Lean version output does not name the pinned commit")
    summary["version"] = {**version, "text": version_text}

    for module in args.modules:
        folder = run_dir / module
        receipt = {"scope": SCOPE, "canonical_acceptance": False, "module": module,
                   "source_sha256": source_hashes[module + ".lean"], "phases": {},
                   "binary_hashes": {k: v["sha256"] for k, v in binaries.items()},
                   "status": "started"}
        summary["modules"].append(receipt)
        record(folder / "receipt.json", receipt)
        require(digest(source / (module + ".lean")) == receipt["source_sha256"],
                "Source changed during run")
        core_dir = next((p for p in paths if (p / "ExactCore.olean").is_file()), None)
        if module != "ExactCore":
            require(core_dir is not None, "ExactCore.olean not found; compile it first or pass --dependency-dir")
            receipt["core_dependency_before"] = artifacts(core_dir, "ExactCore")
            core_here = any(x["module"] == "ExactCore" and x.get("compile_succeeded")
                            for x in summary["modules"][:-1])
            if not core_here:
                require(receipt["core_dependency_before"]["ExactCore.olean"]["sha256"] == EXTERNAL_CORE_SHA256,
                        "External ExactCore.olean differs from the owner-supplied, kernel-checked object digest")
            receipt["core_dependency_source_to_object_provenance"] = (
                "compiled_in_this_run" if core_here else
                "external_object_matches_owner_supplied_digest_prior_compilation_not_repeated_by_this_runner")
        if "compile" in args.phases:
            require(digest(build / (module + ".lean")) == receipt["source_sha256"],
                    "Staged source differs from source binding")
            argv = [binaries["lean"]["path"], "-j1", "-s65536", f"-M{args.memory_mb}",
                    "-DElab.async=false", "-DautoImplicit=false", "-DwarningAsError=true",
                    "-o", module + ".olean", module + ".lean"]
            result = command(argv, build, env, folder, "compile", args.timeout)
            receipt["phases"]["compile"] = result
            receipt["compile_succeeded"] = succeeded(result)
            record(folder / "receipt.json", receipt)
            require(succeeded(result), f"{module} compiler failed; see {result['log']}")
            require((build / (module + ".olean")).is_file(), "Compiler produced no expected object")
            if module != "ExactCore":
                theorem = "OMA.E107CompactProof.exactRange" + module.removeprefix("ExactRange")
                receipt["theorem"] = theorem
                receipt["axioms"] = axioms(Path(result["log"]), theorem)
                receipt["axiom_audit"] = "passed_exact_named_report"
            else:
                receipt["axiom_audit"] = "not_applicable_core_has_no_finite_certificate_theorem"
        receipt["objects_before_kernel"] = artifacts(build, module)
        require(module + ".olean" in receipt["objects_before_kernel"], "Expected object missing")
        if "kernel" in args.phases:
            result = command([binaries["leanchecker"]["path"], "-v", module],
                             build, env, folder, "kernel", args.timeout)
            receipt["phases"]["kernel"] = result
            record(folder / "receipt.json", receipt)
            require(succeeded(result), f"{module} independent kernel checker failed; see {result['log']}")
            require(artifacts(build, module) == receipt["objects_before_kernel"],
                    "Module objects changed during kernel check")
        require(digest(source / (module + ".lean")) == receipt["source_sha256"],
                "Source changed during command execution")
        for name, binary in binaries.items():
            require(digest(Path(binary["path"])) == binary["sha256"],
                    f"{name} binary changed during verification")
        if module != "ExactCore":
            require(artifacts(core_dir, "ExactCore") == receipt["core_dependency_before"],
                    "Core dependency objects changed during verification")
        if "compile" not in args.phases:
            receipt["status"] = "kernel_checked_source_to_object_provenance_unestablished"
            receipt["axiom_audit"] = "not_performed_no_compiler_report_in_this_run"
        elif "kernel" not in args.phases:
            receipt["status"] = "compiled_only_not_independently_kernel_checked"
        else:
            receipt["status"] = ("isolated_numeric_core_verified" if module == "ExactCore"
                                 else "isolated_finite_certificate_checked")
        receipt["finished_utc"] = stamp()
        record(folder / "receipt.json", receipt)
        record(run_dir / "summary.json", summary)
        print(f"{module}: {receipt['status']}", flush=True)


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source-dir", type=Path, default=HERE.parent / "core-input")
    p.add_argument("--toolchain", type=Path, default=WORKSPACE / "runtime-92ea" / "toolchain-v2")
    p.add_argument("--modules", nargs="+", choices=MODULES, default=MODULES[1:])
    p.add_argument("--phases", nargs="+", choices=["compile", "kernel"], default=["compile", "kernel"])
    p.add_argument("--timeout", type=float, default=45 * 60, help="Per-command seconds (default 2700)")
    p.add_argument("--memory-mb", type=int, default=1800, help="Lean -M per-process cap")
    p.add_argument("--build-dir", type=Path, help="Empty for compilation; existing objects for kernel-only")
    p.add_argument("--dependency-dir", action="append", type=Path,
                   help="Import object directory; repeatable; default core-input")
    p.add_argument("--run-dir", type=Path, help="New receipt directory; default native-harness/runs/<UTC>-<pid>")
    args = p.parse_args()
    p.error("timeout and memory-mb must be positive") if args.timeout <= 0 or args.memory_mb <= 0 else None
    p.error("modules and phases must not contain duplicates") if (
        len(set(args.modules)) != len(args.modules) or len(set(args.phases)) != len(args.phases)) else None
    args.modules.sort(key=MODULES.index)
    run_dir = (args.run_dir.resolve() if args.run_dir else
               HERE / "runs" / (datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ") + f"-{os.getpid()}"))
    run_dir.mkdir(parents=True, exist_ok=False)
    summary = {"scope": SCOPE, "canonical_acceptance": False, "started_utc": stamp(),
               "requested_modules": args.modules, "requested_phases": args.phases,
               "timeout_seconds": args.timeout, "modules": [], "status": "started"}
    print(f"Receipts: {run_dir}", flush=True)
    code = 0
    try:
        run(args, summary, run_dir)
        summary["status"] = "requested_isolated_phases_completed"
    except BaseException as exc:
        code = 1
        summary["status"] = "failed_stopped_without_continuing"
        summary["error"] = f"{type(exc).__name__}: {exc}"
        if summary["modules"] and summary["modules"][-1]["status"] == "started":
            receipt = summary["modules"][-1]
            receipt.update({"status": "failed", "error": summary["error"], "finished_utc": stamp()})
            record(run_dir / receipt["module"] / "receipt.json", receipt)
        print(summary["error"], file=sys.stderr, flush=True)
    summary["finished_utc"] = stamp()
    record(run_dir / "summary.json", summary)
    return code


if __name__ == "__main__":
    sys.exit(main())
