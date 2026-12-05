#!/usr/bin/env python3
"""Compile Erdős 41 research modules in pinned Lean or its FormalConjectures environment."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path


PIN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
APPROVED = {"propext", "Classical.choice", "Quot.sound"}
DEFAULT_ROOTS = ("CubicHoleUpstream", "MovingGapUpstream")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)")
AUDIT = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", re.S)
FREE = re.compile(r"'([^']+)' does not depend on any axioms")


def revision(path):
    return subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()


def source_order(folder, roots):
    result = []
    visited = set()
    pending = set()

    def visit(name):
        if name in visited:
            return
        if name in pending:
            raise ValueError("cyclic local import at " + name)
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
            raise ValueError("invalid local module name " + name)
        pending.add(name)
        path = folder / (name + ".lean")
        data = path.read_text(encoding="utf-8")
        for line in data.splitlines():
            match = IMPORT.match(line)
            if match and (folder / (match[1] + ".lean")).is_file():
                visit(match[1])
        pending.remove(name)
        visited.add(name)
        result.append((name, path, data))

    for root in roots:
        visit(root)
    return result


def check(root, args, out):
    folder = Path(__file__).resolve().parent
    items = source_order(folder, root)
    tool = shutil.which(args.lean)
    if tool is None:
        raise ValueError("Lean executable unavailable: " + args.lean)
    version = subprocess.check_output([tool, "--version"], text=True).strip()
    if PIN not in version or "4.33.1" not in version:
        raise ValueError("unexpected Lean version: " + version)
    base = dict(lean_version=version, worker_commit=revision(folder), core_only=args.core_only)
    entries = []
    if not args.core_only:
        fc = args.formal_conjectures.resolve()
        package = fc / ".lake" / "packages" / "mathlib"
        base.update(formal_conjectures_commit=revision(fc), mathlib_commit=revision(package))
        if args.expected_fc and args.expected_fc != base["formal_conjectures_commit"]:
            raise ValueError("FormalConjectures checkout does not match the specified commit")
        inherited = os.environ.get("LEAN_PATH", "")
        if not inherited:
            raise ValueError("run this script with lake env in the pinned FormalConjectures checkout")
        entries = [str(Path(entry).resolve()) for entry in inherited.split(os.pathsep) if entry]
    search = os.pathsep.join([str(out), *entries])
    env = dict(os.environ, LEAN_PATH=search)
    for name, path, data in items:
        local = out / path.name
        local.write_bytes(path.read_bytes())
        obj = out / (name + ".olean")
        cmd = [tool, "-j1", f"-M{args.memory}", "-o", str(obj), local.name]
        run = subprocess.run(cmd, cwd=out, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        log = run.stdout.decode(errors="replace")
        groups = dict(AUDIT.findall(log))
        actual = {ax.strip() for group in groups.values() for ax in group.split(",") if ax.strip()}
        requested = {s.strip().split()[-1].split(".")[-1] for s in data.splitlines()
                     if s.strip().startswith("#print axioms ")}
        named = {s.split(".")[-1] for s in [*groups, *FREE.findall(log)]}
        hashes = {}
        for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"):
            artifact = out / (name + suffix)
            if artifact.is_file() and artifact.stat().st_size:
                hashes[suffix] = hashlib.sha256(artifact.read_bytes()).hexdigest()
        tracked = subprocess.run(["git", "-C", str(folder), "ls-files", "--error-unmatch", path.name],
                                 stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
        matches = tracked and subprocess.run(["git", "-C", str(folder), "diff", "--quiet", "HEAD", "--", path.name]).returncode == 0
        rec = dict(base, module=name, command=cmd, cwd=str(out), LEAN_PATH=search,
                   source_matches_worker_commit=matches, source_sha256=hashlib.sha256(local.read_bytes()).hexdigest(),
                   exit_status=run.returncode, combined_output=log, artifacts=hashes,
                   audited_axioms=sorted(actual), expected_declarations=sorted(requested))
        print(json.dumps(rec, ensure_ascii=False), flush=True)
        if run.returncode or re.search(r"\b(?:error|warning):", log) or ".olean" not in hashes:
            raise RuntimeError("failed to compile " + name)
        if actual - APPROVED or requested - named or (name in root and not requested):
            raise RuntimeError("incomplete or nonstandard axiom audit for " + name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="*", default=DEFAULT_ROOTS)
    parser.add_argument("--formal-conjectures", type=Path, default=Path.cwd())
    parser.add_argument("--expected-fc", help="expected full FormalConjectures commit SHA")
    parser.add_argument("--core-only", action="store_true",
                        help="use only local modules and the official Lean sysroot")
    parser.add_argument("--list", action="store_true", help="print the local modules in dependency order")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--memory", type=int, default=4200)
    args = parser.parse_args()
    if args.list:
        folder = Path(__file__).resolve().parent
        for name, _, _ in source_order(folder, args.modules):
            print(name)
        return
    if args.core_only and args.expected_fc:
        parser.error("--expected-fc requires the FormalConjectures environment")
    if args.memory <= 0:
        parser.error("memory must be positive")
    with tempfile.TemporaryDirectory(prefix="erdos41-fc-moving-") as temp:
        check(args.modules, args, Path(temp))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
