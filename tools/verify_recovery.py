#!/usr/bin/env python3
"""Verify and restore the immutable private research archive; no network/writes to GitHub."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path

BUNDLE_SHA = "0f0bf19f52d331b9b51f6f986af98d0e2c6edd5f0721fbc796043e3076f96c15"
COMMIT = "d61cdc92cb8591a052549f93dd85cf6d58b40f26"
SOURCES = {
    "archives/Shallit_Hankel_Verification_2026-12-02.zip": "8daed6156979cfbbb8314f97db498f213e1d8d9694cd6cbefade272a41ca95ac",
    "archives/shallit-hankel-research-checkpoint-20261202.zip": "d26ace86301563453ef683342f1fc3e42179f13bc9d2ac676f0e5b7ad96f346d",
    "provenance/open-math-research-starter.zip": "ba1e5229cd63358cd616f7b14a1327888c9712ea295bd43926081f4f0e01f2f9",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def git(*args, cwd=None):
    return subprocess.run(["git", *map(str, args)], cwd=cwd, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def verify_manifest(root):
    paths = set(git("ls-files", "-z", cwd=root).decode().rstrip("\0").split("\0"))
    require(len(paths) == 73, f"expected 73 tracked files, found {len(paths)}")
    seen = set()
    for line in (root / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, "invalid manifest line")
        sha, name = match.groups()
        rel = Path(name)
        require(not rel.is_absolute() and ".." not in rel.parts and name not in seen,
                f"unsafe/duplicate manifest path: {name}")
        require(name in paths and (root / rel).is_file() and not (root / rel).is_symlink(),
                f"missing or invalid file: {name}")
        require((root / rel).resolve().is_relative_to(root.resolve()), f"escaping path: {name}")
        require(digest(root / rel) == sha, f"SHA-256 mismatch: {name}")
        seen.add(name)
    require(seen == paths - {"SHA256SUMS"}, "manifest does not cover the entire tracked snapshot")
    require(len(seen) == 72, "expected 72 manifest entries")
    for name, sha in SOURCES.items():
        require(digest(root / name) == sha, f"original archive mismatch: {name}")
    return len(seen)


def restore(bundle, destination):
    require(bundle.is_file(), f"bundle not found: {bundle}")
    require(bundle.stat().st_size == 765170, "bundle length mismatch")
    require(digest(bundle) == BUNDLE_SHA, "bundle SHA-256 mismatch")
    require(not destination.exists(), f"refusing to overwrite {destination}")
    git("clone", "--quiet", "--single-branch", "--branch", "main", bundle, destination)
    require(git("rev-parse", "HEAD", cwd=destination).decode().strip() == COMMIT,
            "wrong recovery commit")
    git("bundle", "verify", bundle, cwd=destination)
    git("fsck", "--full", "--strict", cwd=destination)
    require(not git("status", "--porcelain", cwd=destination), "dirty recovery checkout")
    count = verify_manifest(destination)
    return {"archive_verified": True, "commit": COMMIT, "bundle_sha256": BUNDLE_SHA,
            "tracked_files": 73, "manifest_entries_verified": count,
            "original_archives_verified": SOURCES,
            "scope": "archive integrity only; no Lean verification or publication",
            "original_suranyi_frozen_proof_recovered": False,
            "latest_shallit_root_checkpoint_recovered": False,
            "canonical_merge_verified": False, "prize_award_verified": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path,
                        default=Path(__file__).resolve().parents[1] / "recovery/open-math-handoff.bundle")
    parser.add_argument("--restore", type=Path,
                        help="fresh destination; omit to verify in a temporary directory")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    if args.restore is None:
        with tempfile.TemporaryDirectory(prefix="math-recovery-") as td:
            report = restore(bundle, Path(td) / "recovered")
    else:
        report = restore(bundle, args.restore.resolve())
        report["restored_path"] = str(args.restore.resolve())
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
