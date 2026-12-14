#!/usr/bin/env python3
"""Prepare and byte-bind the genuine Lean 4.33.1 release; no proof acceptance."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
from datetime import datetime, timezone

TOOLCHAIN = "leanprover/lean4:v4.33.1"
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"
ARCHIVE_SHA = "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235"
BINARIES = {
    "bin/lean": "e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550",
    "bin/leanchecker": "84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0",
}

def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()

def write(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")

def now():
    return datetime.now(timezone.utc).isoformat()

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--toolchain", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    args = p.parse_args()
    root, out = args.toolchain.resolve(), args.output.resolve()
    if root.exists() or out.exists():
        raise ValueError("Runtime and evidence destinations must be new")
    root.mkdir(parents=True)
    out.mkdir(parents=True)
    archive = out / "lean-release.tar.zst"
    commands = []
    result = {"session_id": "sess-20261214-0559-941d", "status": "preparing",
              "started_at_utc": now(), "scope": "Runtime preparation only"}

    def run(label, command, timeout):
        a, b = out / (label + ".stdout"), out / (label + ".stderr")
        entry = {"command": [str(x) for x in command], "started_at_utc": now(),
                 "timeout_seconds": timeout, "stdout": a.name, "stderr": b.name}
        with a.open("wb") as stdout, b.open("wb") as stderr:
            proc = subprocess.run(entry["command"], stdout=stdout, stderr=stderr,
                                  timeout=timeout, check=False)
        entry.update(exit_code=proc.returncode, ended_at_utc=now(),
                     stdout_sha256=digest(a), stderr_sha256=digest(b))
        commands.append(entry)
        write(out / "commands.json", commands)
        if proc.returncode:
            raise RuntimeError(label + " failed; raw streams preserved")
        return a.read_bytes(), b.read_bytes()

    try:
        run("download", ["curl", "--fail", "--location", "--retry", "3",
                         "--max-time", "1200", "--output", archive, URL], 1300)
        if digest(archive) != ARCHIVE_SHA:
            raise ValueError("Lean release digest differs from the pinned distribution")
        result["release"] = {"url": URL, "sha256": ARCHIVE_SHA,
                             "bytes": archive.stat().st_size}
        run("extract", ["tar", "--zstd", "-xf", archive, "--strip-components=1",
                        "-C", root], 1200)
        for rel, expected in BINARIES.items():
            if digest(root / rel) != expected:
                raise ValueError("Wrong genuine Lean binary: " + rel)
        version, error = run("version", [root / "bin/lean", "--version"], 30)
        if error or b"version 4.33.1," not in version or COMMIT.encode() not in version:
            raise ValueError("Compiler version mismatch")
        entries = []
        for path in sorted(root.rglob("*")):
            rel = path.relative_to(root).as_posix()
            if path.is_symlink():
                if not path.resolve().is_relative_to(root):
                    raise ValueError("Escaping runtime symlink")
                entries.append({"path": rel, "kind": "symlink",
                                "target": os.readlink(path)})
            elif path.is_file():
                entries.append({"path": rel, "kind": "file",
                                "bytes": path.stat().st_size, "sha256": digest(path)})
        manifest = {"schema_version": 1, "toolchain": TOOLCHAIN,
                    "compiler_commit": COMMIT, "release_sha256": ARCHIVE_SHA,
                    "release_url": URL, "files": entries}
        mp = root / "runtime-manifest.json"
        write(mp, manifest)
        result.update(status="prepared", compiler_version=version.decode().strip(),
                      runtime_manifest_sha256=digest(mp),
                      runtime_manifest=str(mp), runtime_directory=str(root),
                      files_and_symlinks=len(entries))
        archive.unlink()
    except Exception as exc:
        result.update(status="environment_failed", error=type(exc).__name__ + ": " + str(exc))
    finally:
        result["ended_at_utc"] = now()
        write(out / "result.json", result)
    print(json.dumps(result, sort_keys=True))
    return 0 if result["status"] == "prepared" else 1

if __name__ == "__main__":
    sys.exit(main())
