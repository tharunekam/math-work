#!/usr/bin/env python3
"""Restore an isolated pinned Linux toolchain and build the canonical Erdős 1052 import."""
import argparse
import hashlib
import json
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "pins.json").read_text())
MODULES = (HERE / "modules.txt").read_text().splitlines()


def run(*args, cwd=None):
    subprocess.run(args, cwd=cwd, check=True)


def output(*args, cwd=None):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def sha256(path):
    with path.open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def checkout(path, source, verify_only):
    if not (path / ".git").is_dir():
        if verify_only or path.exists() and any(path.iterdir()):
            raise RuntimeError(f"Expected pinned Git checkout in {path}")
        path.mkdir(parents=True, exist_ok=True)
        run("git", "init", "-q", cwd=path)
        run("git", "remote", "add", "origin", source["url"], cwd=path)
        run("git", "fetch", "--depth=1", "--no-tags", "origin", source["rev"], cwd=path)
        run("git", "checkout", "-q", "--detach", "FETCH_HEAD", cwd=path)
    if output("git", "rev-parse", "HEAD", cwd=path) != source["rev"]:
        raise RuntimeError(f"Expected {source['rev']} in {path}")
    run("git", "diff", "--quiet", "HEAD", "--", "*.lean", cwd=path)


def restore_lean(root, verify_only):
    archive = root / "lean-release.tar.zst"
    binary = root / "lean-4.33.1-linux" / "bin" / "lean"
    if not archive.exists() and not verify_only:
        run("curl", "--fail", "--location", "--retry", "3", "--output", str(archive), PINS["lean_release"])
    if archive.stat().st_size != PINS["release_bytes"] or sha256(archive) != PINS["release_sha256"]:
        raise RuntimeError("The release archive did not match the published SHA-256")
    if not binary.exists() and not verify_only:
        run("tar", "--zstd", "-xf", str(archive), "-C", str(root))
    if output(str(binary), "--version") != PINS["lean_version"]:
        raise RuntimeError("Unexpected native Lean version")
    os.environ["PATH"] = str(binary.parent) + os.pathsep + os.environ["PATH"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runtime", type=Path, help="Dedicated toolchain and package directory")
    parser.add_argument("--verify-only", action="store_true", help="Check pinned checkouts and existing outputs")
    args = parser.parse_args()
    root = args.runtime.resolve()
    root.mkdir(parents=True, exist_ok=True)
    formal = root / "formal"
    restore_lean(root, args.verify_only)
    checkout(formal, PINS["formal_conjectures"], args.verify_only)
    manifest = formal / "lake-manifest.json"
    if sha256(manifest) != PINS["lake_manifest_sha256"]:
        raise RuntimeError("Pinned Lake manifest hash disagrees")
    mathlib_packages = {p["name"]: {k: p[k] for k in ("url", "rev")}
                        for p in json.loads(manifest.read_text())["packages"]}
    if mathlib_packages != PINS["lake_packages"]:
        raise RuntimeError("Dependency manifest disagrees with pins.json")
    for name, source in mathlib_packages.items():
        checkout(formal / ".lake" / "packages" / name, source, args.verify_only)

    os.environ.update(LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1", MIMALLOC_ARENA_EAGER_COMMIT="0",
                      MIMALLOC_EAGER_COMMIT="0", MIMALLOC_PURGE_DELAY="0",
                      MATHLIB_CACHE_DIR=str(root / "math-cache"), LAKE_HOME=str(root / "lake-cache"),
                      XDG_CACHE_HOME=str(root / "xdg"))
    # Lean's worker count and Lake's simultaneous modules are separate controls.
    # Building dependency-first, one source at a time bounds both.
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    if not args.verify_only:
        run("lake", "exe", "cache", "get", "Mathlib", cwd=formal)
    if not (formal / ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise RuntimeError("Mathlib aggregate artifact is missing")
    if len(MODULES) != len(set(MODULES)) or len(MODULES) != PINS["module_count"]:
        raise RuntimeError("Invalid dependency order")
    for module in MODULES:
        source = Path(*module.split("."))
        artifact = formal / ".lake/build/lib/lean" / source.with_suffix(".olean")
        if not (formal / source.with_suffix(".lean")).is_file():
            raise RuntimeError(f"Missing source for {module}")
        component = ".".join(f"«{x}»" if x.isdecimal() else x for x in module.split("."))
        if not args.verify_only:
            run("lake", "build", "+" + component + ":olean", cwd=formal)
        if not artifact.is_file():
            raise RuntimeError(f"Missing module {module}")
    print(f"Verified {len(MODULES)} canonical module outputs at {PINS['formal_conjectures']['rev']}")


if __name__ == "__main__":
    main()
