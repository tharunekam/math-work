#!/usr/bin/env python3
"""Install the pinned official Init-only runtime for session 026b row 736.

This is runtime setup, not a proof checker. The unchanged 7a76 verifier
performs the strict compilation, literal contract and independent kernel
gates afterward. No Mathlib download or native proof shortcut is used.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import shutil
import subprocess
import sys
import tarfile
import time

SESSION = "sess-20261214-0607-026b"
URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE_BYTES = 570405234
ARCHIVE_SHA256 = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
RUNTIME_MANIFEST_SHA256 = "5910e1969f7c8ee8b3755437d6d9f015ed9461c06b76ee95cb8477b6f35f62f0"
RUNTIME_FILES = 2531
RUNTIME_BYTES = 632148520
EXE_SHA256 = {
    "bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}
SHARED = {
    "lib/lean/libInit_shared.so",
    "lib/lean/libleanshared_1.so",
    "lib/lean/libleanshared_2.so",
    "lib/lean/libleanshared.so",
    "lib/lean/libLake_shared.so",
}
PREFIX = "lean-4.33.1-linux/"
ENV = {"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8"}


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha_file(path):
    h = hashlib.sha256()
    count = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            h.update(chunk)
            count += len(chunk)
    return count, h.hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def selected(path):
    if path in EXE_SHA256 or path in SHARED:
        return True
    if path in {"lib/lean/Init.olean", "lib/lean/Init.olean.private",
                "lib/lean/Init.olean.server", "lib/lean/Init.ir"}:
        return True
    return path.startswith("lib/lean/Init/") and path.endswith(
        (".olean", ".olean.private", ".olean.server", ".ir"))


def safe_path(name):
    value = PurePosixPath(name)
    need(not value.is_absolute() and ".." not in value.parts and "\\" not in name,
         "unsafe archive member path: " + name)
    return value


def host_details():
    result = {
        "system": platform.system(), "machine": platform.machine(),
        "release": platform.release(), "python": sys.version,
    }
    for path in ["/proc/meminfo", "/sys/fs/cgroup/memory.max",
                 "/sys/fs/cgroup/memory.current"]:
        try:
            result[path] = Path(path).read_text()
        except OSError as error:
            result[path] = {"unavailable": type(error).__name__}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path,
                        help="New setup/evidence directory; runtime is created below it")
    args = parser.parse_args()
    output = args.output.resolve()
    need(not output.exists(), "refusing to overwrite an existing setup directory")
    output.mkdir(parents=True)
    runtime = output / "runtime"
    runtime.mkdir()
    logs = output / "logs"
    logs.mkdir()
    commands = []
    receipt = {
        "schema_version": 1, "session_id": SESSION, "status": "FAILED_RUNTIME_SETUP",
        "started_utc": datetime.now(timezone.utc).isoformat(),
        "setup_source_sha256": sha_file(Path(__file__))[1],
        "host": host_details(), "proof_gates_executed": False,
        "stock_checker_verdict": None, "root_proved": False,
        "toolchain": TOOLCHAIN, "compiler_commit": COMPILER_COMMIT,
        "runtime_uses_init_only": True,
        "reference_upstream_context": {
            "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
            "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
            "scope": "reference pins only; this Init-only proof imports neither package",
            "packages_downloaded_or_built": False,
        },
    }
    archive = output / "lean-4.33.1-linux.tar.zst"

    def run(name, argv, seconds):
        before = time.monotonic()
        stdout = logs / (name + ".stdout")
        stderr = logs / (name + ".stderr")
        row = {"name": name, "argv": argv, "cwd": str(output), "environment": ENV,
               "timeout_seconds": seconds,
               "started_utc": datetime.now(timezone.utc).isoformat()}
        commands.append(row)
        try:
            with stdout.open("wb") as out, stderr.open("wb") as err:
                process = subprocess.run(argv, cwd=output, env=ENV, stdout=out,
                                         stderr=err, timeout=seconds, check=False)
            row["exit_code"] = process.returncode
            need(process.returncode == 0, "setup command failed: " + name)
        finally:
            row["elapsed_seconds"] = time.monotonic() - before
            for stream in [stdout, stderr]:
                if stream.exists():
                    size, digest = sha_file(stream)
                    row[stream.suffix[1:]] = {"path": str(stream.relative_to(output)),
                                            "bytes": size, "sha256": digest}
            write_json(output / "setup-commands.json", commands)
        return stdout.read_bytes(), stderr.read_bytes()

    try:
        need(platform.system() == "Linux" and platform.machine() == "x86_64",
             "the pinned release requires Linux x86_64")
        need(shutil.which("curl", path=ENV["PATH"]) is not None, "curl is required")
        need(shutil.which("zstd", path=ENV["PATH"]) is not None, "zstd is required")
        run("download", ["curl", "--fail", "--location", "--retry", "3",
             "--connect-timeout", "30", "--max-time", "1200", "--output", str(archive), URL], 1230)
        size, digest = sha_file(archive)
        need((size, digest) == (ARCHIVE_BYTES, ARCHIVE_SHA256),
             "full official compressed release byte count or SHA-256 differs")
        receipt["official_archive"] = {
            "url": URL, "bytes": size, "sha256": digest,
            "all_compressed_bytes_hashed_before_extraction": True,
        }
        write_json(output / "runtime-setup.json", receipt)

        # The release is authenticated before opening its tar stream. Select
        # the exact same official bytes whose deterministic manifest was
        # authenticated independently before the local executor went offline.
        argv = ["zstd", "--decompress", "--stdout", str(archive)]
        before = time.monotonic()
        stderr = logs / "extract.stderr"
        row = {"name": "extract", "argv": argv, "cwd": str(output), "environment": ENV,
               "stdout_role": "tar stream consumed by Python tarfile without shell extraction",
               "started_utc": datetime.now(timezone.utc).isoformat()}
        commands.append(row)
        rows = []
        process = None
        try:
            with stderr.open("wb") as err:
                process = subprocess.Popen(argv, cwd=output, env=ENV,
                                           stdout=subprocess.PIPE, stderr=err)
                with tarfile.open(fileobj=process.stdout, mode="r|") as tar:
                    for member in tar:
                        safe_path(member.name)
                        if member.isdir() and member.name.rstrip("/") == PREFIX.rstrip("/"):
                            continue
                        need(member.name.startswith(PREFIX),
                             "unexpected official archive prefix: " + member.name)
                        name = member.name[len(PREFIX):]
                        if not name or member.isdir() or not selected(name):
                            continue
                        need(member.isfile(), "selected runtime entry is not regular: " + name)
                        target = runtime / safe_path(name)
                        target.parent.mkdir(parents=True, exist_ok=True)
                        h = hashlib.sha256()
                        count = 0
                        with tar.extractfile(member) as src, target.open("xb") as dst:
                            while chunk := src.read(1024 * 1024):
                                dst.write(chunk)
                                h.update(chunk)
                                count += len(chunk)
                        need(count == member.size, "truncated selected runtime entry: " + name)
                        target.chmod(member.mode & 0o777)
                        rows.append({"kind": "file", "path": name, "bytes": count,
                                     "sha256": h.hexdigest()})
                while process.stdout.read(1024 * 1024):
                    pass
                row["exit_code"] = process.wait(timeout=30)
                need(row["exit_code"] == 0 and stderr.read_bytes() == b"",
                     "zstd extraction failed or emitted diagnostics")
        finally:
            if process is not None and process.poll() is None:
                process.kill()
                process.wait()
            row["elapsed_seconds"] = time.monotonic() - before
            if stderr.exists():
                count, digest = sha_file(stderr)
                row["stderr"] = {"path": str(stderr.relative_to(output)),
                                 "bytes": count, "sha256": digest}
            write_json(output / "setup-commands.json", commands)

        need(len(rows) == RUNTIME_FILES and sum(r["bytes"] for r in rows) == RUNTIME_BYTES,
             "Init runtime file count or total bytes differs")
        manifest = {
            "schema_version": 1, "toolchain": TOOLCHAIN,
            "compiler_commit": COMPILER_COMMIT, "release_sha256": ARCHIVE_SHA256,
            "release_url": URL, "files": sorted(rows, key=lambda r: r["path"]),
        }
        manifest_path = runtime / "runtime-manifest.json"
        write_json(manifest_path, manifest)
        manifest_bytes, manifest_sha = sha_file(manifest_path)
        need(manifest_sha == RUNTIME_MANIFEST_SHA256,
             "deterministic official runtime manifest differs from independent pin")
        for name, expected in EXE_SHA256.items():
            need(sha_file(runtime / name)[1] == expected, "wrong official executable: " + name)
        actual = {str(p.relative_to(runtime)) for p in runtime.rglob("*")
                  if p.is_file() or p.is_symlink()}
        need(actual == {r["path"] for r in rows} | {"runtime-manifest.json"},
             "unexpected runtime payload")
        stdout, stderr_raw = run("lean-version", [str(runtime / "bin/lean"), "--version"], 30)
        expected = ("Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit "
                    + COMPILER_COMMIT + ", Release)\n").encode()
        need(stdout == expected and stderr_raw == b"", "official executable version differs")
        receipt.update({
            "status": "AUTHENTICATED_OFFICIAL_INIT_RUNTIME",
            "runtime_root": str(runtime),
            "runtime_manifest": {
                "path": str(manifest_path.relative_to(output)),
                "bytes": manifest_bytes, "sha256": manifest_sha,
            },
            "selected_files": len(rows), "selected_regular_bytes": RUNTIME_BYTES,
            "executables": EXE_SHA256, "compiler_version": stdout.decode().strip(),
        })
    except BaseException as error:
        receipt["failure"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        receipt["finished_utc"] = datetime.now(timezone.utc).isoformat()
        receipt["commands"] = commands
        receipt["remaining_disk_bytes"] = shutil.disk_usage(output).free
        write_json(output / "runtime-setup.json", receipt)
        print(json.dumps({
            "status": receipt["status"], "receipt": str(output / "runtime-setup.json"),
            "runtime": str(runtime), "manifest_sha256": RUNTIME_MANIFEST_SHA256,
            "failure": receipt.get("failure"),
        }), flush=True)
    return 0 if receipt["status"] == "AUTHENTICATED_OFFICIAL_INIT_RUNTIME" else 1


if __name__ == "__main__":
    sys.exit(main())
