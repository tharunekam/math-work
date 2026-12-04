#!/usr/bin/env python3
"""Hydrate nine exact pinned Git blobs without changing worktree or index."""
import argparse
from datetime import datetime, timezone
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import tarfile
import time


CHECKER = "28137309a673f0c99b37932e5d846b5be4ae59dc"
ARCHIVE_SHA256 = "3a7edc4678775af7da5225f19d97f766886278161b127900c97977943fd797c7"
MANIFEST_SHA256 = "2696c3648964dd338c19f102ed5f4c2fa039eaac02b0efaea0cd0064b578c1ad"


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def snapshot(root, excluded):
    """Record bytes, symlink targets and modes without touching the Git index."""
    rows = []
    for directory, dirs, files in os.walk(root, followlinks=False):
        base = Path(directory)
        dirs[:] = sorted(name for name in dirs if base / name not in excluded)
        for name in sorted(dirs + files):
            path = base / name
            relative = path.relative_to(root).as_posix()
            info = path.lstat()
            row = {"path": relative, "mode": stat.S_IMODE(info.st_mode)}
            if path.is_symlink():
                row.update(kind="symlink", target=os.readlink(path))
            elif path.is_dir():
                row.update(kind="directory")
            elif path.is_file():
                data = path.read_bytes()
                row.update(kind="file", bytes=len(data), sha256=sha256(data))
            else:
                raise ValueError("unsupported checkout entry: " + relative)
            rows.append(row)
    return rows


def validate_bundle(manifest_path, archive_path):
    manifest_bytes, archive_bytes = manifest_path.read_bytes(), archive_path.read_bytes()
    require(sha256(manifest_bytes) == MANIFEST_SHA256, "canonical cache manifest differs")
    require(sha256(archive_bytes) == ARCHIVE_SHA256, "canonical cache archive differs")
    manifest = json.loads(manifest_bytes)
    require(manifest["checker_commit"] == CHECKER and manifest["archive_sha256"] == ARCHIVE_SHA256,
            "wrong cache provenance")
    require(len(archive_bytes) == manifest["archive_size"], "wrong archive size")
    entries = manifest["entries"]
    require(len(entries) == 9 and len({item["path"] for item in entries}) == 9,
            "expected exactly nine canonical inputs")
    wanted = {item["path"]: item for item in entries}
    payloads = {}
    with tarfile.open(fileobj=io.BytesIO(archive_bytes), mode="r:gz") as archive:
        for member in archive.getmembers():
            name = member.name
            path = PurePosixPath(name)
            require(member.isfile() and not path.is_absolute() and
                    path.parts[0] == "reductions" and ".." not in path.parts and
                    path.as_posix() == name and name in wanted and name not in payloads,
                    "unexpected or unsafe archive entry")
            item = wanted[name]
            require(member.size == item["bytes"] and member.size <= 1048576,
                    "wrong canonical entry size")
            data = archive.extractfile(member).read()
            require(len(data) == item["bytes"] and sha256(data) == item["sha256"],
                    "canonical bytes differ from their manifest")
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            require(blob == item["git_blob"], "canonical Git blob identity differs")
            payloads[name] = data
    require(set(payloads) == set(wanted), "canonical archive is incomplete")
    return manifest, payloads


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("checker", "manifest", "archive", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    checker, manifest_path, archive_path, results = [path.resolve() for path in
        (args.checker, args.manifest, args.archive, args.results)]
    require(not results.is_relative_to(checker), "receipts must remain outside the checker checkout")
    results.mkdir(parents=True, exist_ok=True)
    receipt = {"scope": "exact_canonical_git_object_cache_only", "checker_commit": CHECKER,
               "checker_path": str(checker),
               "archive_sha256": ARCHIVE_SHA256, "manifest_sha256": MANIFEST_SHA256,
               "status": "UNVERIFIED", "official_checked": False, "target_complete": False,
               "worktree_unchanged": False, "index_and_git_metadata_unchanged": False,
               "commands": [], "materialized_objects": [],
               "transport_policy": "empty GIT_ALLOW_PROTOCOL plus command-scoped protocol.allow=never",
               "started_at": datetime.now(timezone.utc).isoformat()}
    before_worktree = before_metadata = None
    gitdir = checker / ".git"
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    # Empty allowlist also overrides a preexisting protocol.<scheme>.allow.
    # This applies only to these local Git subprocesses, never to later checks.
    env["GIT_ALLOW_PROTOCOL"] = ""

    def git(arguments, payload=None):
        # Local cache preparation never needs transport. This command-scoped
        # setting is not written to config or passed to the canonical checker.
        command = ["git", "-c", "protocol.allow=never", "-C", str(checker), *arguments]
        label = f"git-{len(receipt['commands']):02d}"
        started = time.monotonic()
        run = subprocess.run(command, input=payload, capture_output=True, env=env, timeout=30)
        (results / (label + ".stdout")).write_bytes(run.stdout)
        (results / (label + ".stderr")).write_bytes(run.stderr)
        row = {"command": command, "exit_code": run.returncode,
               "seconds": time.monotonic() - started,
               "input_sha256": sha256(payload) if payload is not None else None,
               "stdout_sha256": sha256(run.stdout), "stderr_sha256": sha256(run.stderr)}
        receipt["commands"].append(row)
        print(json.dumps({"event": "cache_warmup_command", **row}), flush=True)
        require(run.returncode == 0, "local Git cache operation failed: " + run.stderr.decode(errors="replace"))
        return run.stdout

    code = 1
    try:
        manifest, payloads = validate_bundle(manifest_path, archive_path)
        require(gitdir.is_dir() and not gitdir.is_symlink(), "expected a standalone checker Git directory")
        require(not os.path.lexists(gitdir / "index.lock"), "preexisting index.lock; refusing to delete or reuse it")
        before_worktree = snapshot(checker, {gitdir})
        before_metadata = snapshot(gitdir, {gitdir / "objects"})
        require(git(["rev-parse", "HEAD"]).decode().strip() == CHECKER, "checker HEAD differs from pin")
        paths = [item["path"] for item in manifest["entries"]]
        tree = git(["ls-tree", "-z", CHECKER, "--", *paths])
        found = {}
        for row in tree.split(b"\0"):
            if not row:
                continue
            metadata, path = row.split(b"\t", 1)
            mode, kind, blob = metadata.decode().split()
            require(mode == "100644" and kind == "blob", "unexpected canonical tree entry")
            found[path.decode()] = blob
        require(found == {item["path"]: item["git_blob"] for item in manifest["entries"]},
                "cache blobs do not equal the exact pinned Git tree")
        # All provenance and bytes are validated before any object is added.
        for item in manifest["entries"]:
            blob = git(["hash-object", "-w", "--stdin"], payloads[item["path"]]).decode().strip()
            require(blob == item["git_blob"], "Git materialized a different object")
            resident = git(["cat-file", "blob", blob])
            require(resident == payloads[item["path"]] and sha256(resident) == item["sha256"],
                    "resident object differs from the exact validated bytes")
            receipt["materialized_objects"].append(item)
        require(git(["rev-parse", "HEAD"]).decode().strip() == CHECKER, "checker HEAD changed")
        require(not os.path.lexists(gitdir / "index.lock"), "cache preparation left an index lock")
        receipt["status"] = "CACHE_WARMED"
        code = 0
    except Exception as error:
        receipt["error"] = str(error)
    finally:
        if before_worktree is not None:
            receipt["worktree_unchanged"] = snapshot(checker, {gitdir}) == before_worktree
            receipt["index_and_git_metadata_unchanged"] = snapshot(gitdir, {gitdir / "objects"}) == before_metadata
            if not (receipt["worktree_unchanged"] and receipt["index_and_git_metadata_unchanged"]):
                receipt.update(status="UNVERIFIED", error="checkout or non-object Git metadata changed")
                code = 1
        receipt["finished_at"] = datetime.now(timezone.utc).isoformat()
        (results / "cache-warmup.json").write_text(json.dumps(receipt, indent=2) + "\n")
        print(json.dumps(receipt, sort_keys=True), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
