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
RUNTIME_MANIFEST_SHA256 = "58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a"
ACCEPTED_MANIFEST_BYTES = 760819
ACCEPTED_MANIFEST_BLOB = "30dcb0925e7afc63117c3aa76bdb9c705309df91"
RUNTIME_FILES = 3811
RUNTIME_BYTES = 654979736
EXE_SHA256 = {
    "bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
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
    parser.add_argument("--accepted-runtime-manifest", type=Path,
                        default=Path(__file__).with_name("accepted-runtime-manifest.json"),
                        help="Exact accepted row607 runtime manifest, pinned by byte hash")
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
        accepted_raw = args.accepted_runtime_manifest.read_bytes()
        need(len(accepted_raw) == ACCEPTED_MANIFEST_BYTES and
             hashlib.sha256(accepted_raw).hexdigest() == RUNTIME_MANIFEST_SHA256 and
             hashlib.sha1(b"blob " + str(len(accepted_raw)).encode() + b"\0" + accepted_raw).hexdigest()
             == ACCEPTED_MANIFEST_BLOB, "exact accepted runtime manifest bytes differ")
        accepted = json.loads(accepted_raw)
        need(accepted["schema_version"] == 1 and accepted["toolchain"] == TOOLCHAIN and
             accepted["compiler_commit"] == COMPILER_COMMIT and
             accepted["release_sha256"] == ARCHIVE_SHA256 and accepted["release_url"] == URL,
             "accepted runtime manifest release pins differ")
        entries = accepted["files"]
        wanted = {}
        for entry in entries:
            name = entry["path"]
            need(str(safe_path(name)) == name and name not in wanted,
                 "noncanonical or duplicate accepted runtime path")
            need(entry["kind"] in {"file", "symlink"}, "unsupported accepted runtime entry")
            wanted[name] = entry
        need(len(entries) == RUNTIME_FILES and
             sum(r["bytes"] for r in entries if r["kind"] == "file") == RUNTIME_BYTES,
             "accepted runtime manifest dimensions differ")
        receipt["accepted_runtime_manifest"] = {
            "bytes": len(accepted_raw), "sha256": RUNTIME_MANIFEST_SHA256,
            "git_blob": ACCEPTED_MANIFEST_BLOB,
            "origin": "accepted original row607 complete run archive evidence/run-001/runtime-manifest.json",
        }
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

        # Restore every payload named by the accepted row607 manifest,
        # including Init .ir.sig files, .ilean files and runtime auxiliaries.
        # The complete official release is authenticated before tar parsing.
        argv = ["zstd", "--decompress", "--stdout", str(archive)]
        before = time.monotonic()
        stderr = logs / "extract.stderr"
        row = {"name": "extract", "argv": argv, "cwd": str(output), "environment": ENV,
               "stdout_role": "tar stream consumed by Python tarfile without shell extraction",
               "started_utc": datetime.now(timezone.utc).isoformat()}
        commands.append(row)
        rows, links, seen = [], [], set()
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
                        if not name or member.isdir() or name not in wanted:
                            continue
                        need(name not in seen, "duplicate selected archive member: " + name)
                        seen.add(name)
                        expected_entry = wanted[name]
                        target = runtime / safe_path(name)
                        target.parent.mkdir(parents=True, exist_ok=True)
                        if expected_entry["kind"] == "symlink":
                            need(member.issym() and member.linkname == expected_entry["target"],
                                 "accepted symlink target differs: " + name)
                            need(not Path(member.linkname).is_absolute() and
                                 (target.parent / member.linkname).resolve().is_relative_to(runtime),
                                 "accepted symlink escapes runtime: " + name)
                            links.append((target, member.linkname))
                            rows.append(expected_entry)
                            continue
                        need(member.isfile() and member.size == expected_entry["bytes"],
                             "accepted regular file type or size differs: " + name)
                        h = hashlib.sha256()
                        count = 0
                        with tar.extractfile(member) as src, target.open("xb") as dst:
                            while chunk := src.read(1024 * 1024):
                                dst.write(chunk)
                                h.update(chunk)
                                count += len(chunk)
                        need(count == member.size, "truncated selected runtime entry: " + name)
                        target.chmod(member.mode & 0o777)
                        need(h.hexdigest() == expected_entry["sha256"],
                             "accepted runtime file digest differs: " + name)
                        rows.append(expected_entry)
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

        need(seen == set(wanted) and len(rows) == RUNTIME_FILES and
             sum(r["bytes"] for r in rows if r["kind"] == "file") == RUNTIME_BYTES,
             "accepted runtime extraction inventory differs")
        for target, link in links:
            target.symlink_to(link)
        # Preserve the accepted manifest's exact original serialization.
        manifest_path = runtime / "runtime-manifest.json"
        manifest_path.write_bytes(accepted_raw)
        manifest_bytes, manifest_sha = sha_file(manifest_path)
        need(manifest_sha == RUNTIME_MANIFEST_SHA256, "copied accepted manifest differs")
        for entry in entries:
            path = runtime / entry["path"]
            need(path.resolve().is_relative_to(runtime), "runtime payload escapes root")
            if entry["kind"] == "symlink":
                need(path.is_symlink() and os.readlink(path) == entry["target"],
                     "restored runtime symlink differs")
            else:
                need(path.is_file() and not path.is_symlink() and
                     sha_file(path) == (entry["bytes"], entry["sha256"]),
                     "restored runtime payload differs")
        need(args.accepted_runtime_manifest.read_bytes() == accepted_raw,
             "accepted runtime source manifest changed during setup")
        for name, expected in EXE_SHA256.items():
            need(sha_file(runtime / name)[1] == expected, "wrong official executable: " + name)
        actual = {str(p.relative_to(runtime)) for p in runtime.rglob("*")
                  if p.is_file() or p.is_symlink()}
        need(actual == set(wanted) | {"runtime-manifest.json"},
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
