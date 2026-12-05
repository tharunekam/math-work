#!/usr/bin/env python3
"""Replay the pinned core-only Erdős 41 frontier modules and print checker receipts."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+([A-Za-z0-9_.]+)\s*(?:--.*)?$")
NAME = re.compile(r"[A-Za-z][A-Za-z0-9_]*")
OUTPUTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay(roots, source_dir, build_dir, binary, memory, commit, version):
    fingerprints = {}
    active = set()
    env = dict(os.environ, LEAN_PATH=str(build_dir))

    def check(name):
        if name in fingerprints:
            return fingerprints[name]
        if name in active:
            raise ValueError(f"cyclic source import through {name}")
        active.add(name)
        source = source_dir / f"{name}.lean"
        data = source.read_bytes()
        dependencies = []
        for line in data.decode().splitlines():
            match = IMPORT.fullmatch(line)
            if match is None:
                continue
            module = match.group(1)
            if (source_dir / f"{module}.lean").is_file():
                dependencies.append((module, check(module)))
            elif not module.startswith(("Init.", "Lean.", "Std.")) and module not in {"Init", "Lean", "Std"}:
                raise ValueError(f"{name} imports {module}, which requires an external package")
        active.remove(name)

        tracked = subprocess.run(["git", "-C", str(source_dir), "ls-files", "--error-unmatch", name + ".lean"],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        matches = tracked and subprocess.run(["git", "-C", str(source_dir), "diff", "--quiet", "HEAD", "--", name + ".lean"]).returncode == 0
        source_hash = digest(data)
        key = digest(json.dumps([version, name, source_hash, dependencies]).encode())
        receipt_file = build_dir / f"{name}.verified.json"
        files = [build_dir / (name + suffix) for suffix in OUTPUTS]
        if receipt_file.exists():
            saved = json.loads(receipt_file.read_text())
            if saved.get("fingerprint") == key and all(
                path.is_file() and path.stat().st_size and digest(path.read_bytes()) == saved.get("objects", {}).get(path.name)
                for path in files
            ):
                print(json.dumps({"reused": name, "source_commit": commit, "source_matches_commit": matches, "checker_receipt": saved}), flush=True)
                fingerprints[name] = key
                return key

        local_source = build_dir / source.name
        local_source.write_bytes(data)
        cmd = [binary, f"-M{memory}", "-j1", "-o", f"{name}.olean", source.name]
        result = subprocess.run(cmd, cwd=build_dir, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = result.stdout.decode(errors="replace")
        entry = {"module": name, "source_commit": commit, "source_matches_commit": matches, "source_sha256": source_hash,
                 "lean_version": version, "cwd": str(build_dir), "LEAN_PATH": str(build_dir),
                 "command": cmd, "combined_output": output, "exit_status": result.returncode, "fingerprint": key}
        if result.returncode or any(token in output for token in ("warning:", "error:", "sorryAx")):
            print(json.dumps(entry), flush=True)
            raise RuntimeError(f"kernel verification failed for {name}")
        if not all(path.is_file() and path.stat().st_size for path in files):
            raise RuntimeError(f"incomplete kernel objects for {name}")
        entry["objects"] = {path.name: digest(path.read_bytes()) for path in files}
        temp = receipt_file.with_suffix(".tmp")
        temp.write_text(json.dumps(entry, indent=2) + "\n")
        temp.replace(receipt_file)
        print(json.dumps(entry), flush=True)
        fingerprints[name] = key
        return key

    for root in roots:
        check(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="Core-only research module names, without .lean")
    parser.add_argument("--build-dir", type=Path, required=True, help="Dedicated, resumable directory for objects and receipts")
    parser.add_argument("--lean", default="lean", help="Pinned Lean executable")
    parser.add_argument("--memory", type=int, default=4200, help="Lean -M limit in MB")
    args = parser.parse_args()
    if any(not NAME.fullmatch(name) for name in args.modules):
        parser.error("supply simple Lean module names")
    folder = Path(__file__).resolve().parent
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    if "4.33.1" not in version or PIN not in version:
        parser.error(f"expected Lean 4.33.1 {PIN}, got {version}")
    commit = subprocess.check_output(["git", "-C", str(folder), "rev-parse", "HEAD"], text=True).strip()
    build = args.build_dir.resolve()
    if build == folder:
        parser.error("use a dedicated object directory")
    if args.memory <= 0:
        parser.error("memory must be positive")
    binary = shutil.which(args.lean)
    if binary is None:
        parser.error(f"cannot find {args.lean}")
    build.mkdir(parents=True, exist_ok=True)
    marker = build / ".frontier-replay-v1"
    if not marker.exists() and any(build.iterdir()):
        parser.error("the build directory contains files from another run or project")
    with marker.open("a+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        replay(args.modules, folder, build, str(Path(binary).resolve()), args.memory, commit, version)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
