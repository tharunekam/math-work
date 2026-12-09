#!/usr/bin/env python3
"""Compile a named core-Lean closure in an empty directory and replay each new object.

Usage: python3 replay.py SOURCE_DIRECTORY NEW_OUTPUT_DIRECTORY MODULE [MODULE ...]
Put the 4.33.1 release's bin directory on PATH. List modules in dependency order.
The output keeps all source bytes, the new objects, logs, and a SHA-256 manifest.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

GIT_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def stock_artifacts(root):
    out = {}
    for public in [root / "Init.olean", *sorted((root / "Init").rglob("*.olean"))]:
        name = ".".join(public.relative_to(root).with_suffix("").parts)
        artifacts = [public, Path(str(public) + ".server"), Path(str(public) + ".private")]
        ir = public.with_suffix(".ir")
        artifacts_ir = [Path(str(ir) + ".sig"), ir]
        out[name] = [[str(p) for p in paths if p.is_file()]
                     for paths in [artifacts, artifacts_ir]]
    return out


def checked_run(args, out, env, tag):
    for attempt in range(1, 5):
        log = out / f"{tag}.attempt{attempt}.log"
        start = time.monotonic()
        with log.open("w") as f:
            result = subprocess.run(args, cwd=out, env=env, stdout=f, stderr=f)
        elapsed = round(time.monotonic() - start, 3)
        if result.returncode == 0:
            return {"command": args, "exit": 0, "elapsed_seconds": elapsed,
                    "attempt": attempt, "log": log.name, "log_sha256": digest(log)}
        if result.returncode not in (-9, 137) or attempt == 4:
            raise RuntimeError(f"{tag}: {result.returncode}; see {log}")
        print(f"{tag}: SIGKILL, retry {attempt + 1}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sources", type=Path)
    parser.add_argument("build", type=Path)
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    out = args.build.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if list(out.iterdir()):
        parser.error("the output directory must be empty")
    if len(args.modules) != len(set(args.modules)):
        parser.error("list each module once")
    lean_path = shutil.which("lean")
    if not lean_path:
        parser.error("lean is absent from PATH")
    lean = Path(lean_path).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if "version 4.33.1," not in version or GIT_COMMIT not in version:
        parser.error("release 4.33.1 at the expected commit is required")
    release = Path(subprocess.check_output([str(lean), "--print-prefix"], text=True).strip())
    checker = Path(shutil.which("leanchecker") or release / "bin/leanchecker")
    out_env = {**os.environ, "PATH": str(lean.parent) + os.pathsep + os.environ["PATH"],
               "LEAN_PATH": str(out), "LEAN_NUM_THREADS": "1", "MALLOC_ARENA_MAX": "1"}
    if not checker.is_file():
        parser.error("the pinned leanchecker is absent")
    stock = stock_artifacts(release / "lib/lean")
    manifest = {"compiler_version": version, "initial_output_empty": True,
                "standard_modules_mapped": len(stock), "modules": []}
    preceding = set()
    for module in args.modules:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", module):
            parser.error(f"invalid module name {module!r}")
        dst = out / (module + ".lean")
        shutil.copyfile(args.sources / dst.name, dst)
        imports = re.findall(r"^(?:public )?import\s+([\w.]+)", dst.read_text(), re.M)
        if any(m != "Init" and not m.startswith("Init.") and m not in preceding for m in imports):
            parser.error(f"{module} imports an undeclared or later project module")
        manifest["modules"].append({"name": module, "imports": imports,
                                    "source_sha256": digest(dst), "source_git_blob": git_blob(dst)})
        preceding.add(module)
    write_json(out / "receipt.json", manifest)
    project = {}
    for row in manifest["modules"]:
        m = row["name"]
        setup = out / (m + ".setup.json")
        write_json(setup, {"name": m, "isModule": False, "importArts": {**stock, **project},
                           "dynlibs": [], "plugins": [], "options": {}})
        obj = out / (m + ".olean")
        command = [str(lean), "--setup=" + setup.name, "--root=.", "-DElab.async=false",
                   "-j1", "-DwarningAsError=true", "-o", obj.name, m + ".lean"]
        row["compile"] = checked_run(command, out, out_env, m + ".compile")
        if not obj.exists() or not obj.stat().st_size:
            raise RuntimeError(f"{m}: compiler produced no nonempty object")
        row["object_sha256"] = digest(obj)
        row["independent_checker"] = checked_run([str(checker), m], out, out_env, m + ".check")
        project[m] = [[str(obj)], []]
        write_json(out / "receipt.json", manifest)
        print(m, row["compile"]["elapsed_seconds"], row["independent_checker"]["elapsed_seconds"],
              flush=True)


if __name__ == "__main__":
    main()
