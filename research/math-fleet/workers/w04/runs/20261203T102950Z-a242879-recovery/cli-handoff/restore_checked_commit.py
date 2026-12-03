#!/usr/bin/env python3
"""Restore the exact A242879 candidate as local Git objects, without moving refs."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF_PATH = "proofs/oeis-a242879.R1.H1.lean"
PROOF_BYTES = 129667
PROOF_SHA256 = "b8b9f5f662b4d1d7b26062b6cf62fc02776a04fc02da3ba5e9fea1ca506e7c80"
PROOF_BLOB = "810c6dca911db57dca983fa10250f4454f5f6912"
RAW_BYTES = 553
RAW_SHA256 = "8bd71a4b9aeafd55964df31c7f4bde248a515b006add9ec97b9aa8b872baae95"
PARENT = "39fbfc5d06b11b30d423c117e3f2e6d48a82bce6"
TREE = "f63a4e08accb2f5d41660777347285e64aa3041a"
HEAD = "7a5f9d1422de195477abd7d1c0c5bb8d5dc2c163"


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def object_id(kind, raw):
    return hashlib.sha1(f"{kind} {len(raw)}\0".encode() + raw).hexdigest()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def read_bound(path, size, digest, kind, oid):
    raw = path.read_bytes()
    require(len(raw) == size and sha256(raw) == digest and object_id(kind, raw) == oid,
            f"{path.name} differs from the fixed hash or size")
    return raw


def git(directory, *args, data=None, env):
    cmd = ["git", "-C", str(directory), "-c", "protocol.allow=never",
           "-c", "core.hooksPath=" + os.devnull, "-c", "core.fsmonitor=false",
           "-c", "gc.auto=0", *args]
    process = subprocess.run(cmd, input=data, capture_output=True, env=env, check=False)
    if process.returncode:
        detail = process.stderr.decode(errors="replace").strip()
        raise ValueError(f"git {args[0]} failed ({process.returncode}): {detail}")
    return process.stdout


def contents_if_present(path):
    if not path.exists():
        return None
    with path.open("rb") as file:
        digest = hashlib.sha256()
        for chunk in iter(lambda: file.read(1024 * 1024), b""):
            digest.update(chunk)
        return digest.hexdigest()


def protected_state(destination, env):
    def admin_path(name):
        return Path(os.fsdecode(git(destination, "rev-parse", "--path-format=absolute",
                                    "--git-path", name, env=env).rstrip(b"\n")))
    snapshot = {
        "HEAD_file_sha256": contents_if_present(admin_path("HEAD")),
        "index_sha256": contents_if_present(admin_path("index")),
        "refs_sha256": sha256(git(destination, "for-each-ref",
                                  "--format=%(refname)%00%(objectname)%00%(symref)", env=env)),
    }
    if git(destination, "rev-parse", "--is-bare-repository", env=env).strip() == b"false":
        top = Path(os.fsdecode(git(destination, "rev-parse", "--show-toplevel", env=env).rstrip(b"\n")))
        # The program never writes into the worktree; also check the named proof if present.
        p = top / PROOF_PATH
        if p.is_symlink():
            snapshot["worktree_proof_symlink"] = os.readlink(p)
        elif p.is_file():
            snapshot["worktree_proof_sha256"] = contents_if_present(p)
        else:
            snapshot["worktree_proof_sha256"] = None
    return snapshot


def validate_graph(repo, env):
    require(git(repo, "rev-parse", f"{HEAD}^{{tree}}", env=env).strip().decode() == TREE,
            "Commit tree mismatch")
    headers = git(repo, "cat-file", "commit", HEAD, env=env).split(b"\n\n", 1)[0].splitlines()
    require([h for h in headers if h.startswith(b"parent ")] == [b"parent " + PARENT.encode()],
            "The candidate's sole parent must be the pinned canonical base")
    require(not git(repo, "ls-tree", PARENT, "--", PROOF_PATH, env=env), "Proof already exists at parent")
    slot = git(repo, "ls-tree", HEAD, "--", PROOF_PATH, env=env)
    require(slot == f"100644 blob {PROOF_BLOB}\t{PROOF_PATH}\n".encode(), "Wrong proof slot")
    diff = git(repo, "diff-tree", "--no-commit-id", "--no-renames", "--no-abbrev",
               "--raw", "-r", PARENT, HEAD, env=env)
    expected = f":000000 100644 {'0'*40} {PROOF_BLOB} A\t{PROOF_PATH}\n".encode()
    require(diff == expected, "The full parent-to-head diff must be the one original path addition")


def restore(destination, source, raw_commit, verify_only):
    proof = read_bound(source, PROOF_BYTES, PROOF_SHA256, "blob", PROOF_BLOB)
    commit = read_bound(raw_commit, RAW_BYTES, RAW_SHA256, "commit", HEAD)
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_ALLOW_PROTOCOL="",
               GIT_PROTOCOL_FROM_USER="0", GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1",
               GIT_NO_REPLACE_OBJECTS="1", GIT_OPTIONAL_LOCKS="0")
    destination = destination.resolve(strict=True)
    require(git(destination, "rev-parse", "--show-object-format", env=env).strip() == b"sha1",
            "Destination must be an existing SHA-1 Git repository")
    require(git(destination, "cat-file", "-t", PARENT, env=env).strip() == b"commit",
            "Canonical parent must already be present locally")
    store_path = os.fsdecode(git(destination, "rev-parse", "--path-format=absolute",
                                 "--git-path", "objects", env=env).rstrip(b"\n"))
    require("\n" not in store_path and "\r" not in store_path, "Unsupported object directory name")
    initial = protected_state(destination, env)
    with tempfile.TemporaryDirectory(prefix="a242879-restore-") as tmp:
        quarantine = Path(tmp) / "stage.git"
        git(tmp, "init", "--bare", "--quiet", "--object-format=sha1", str(quarantine), env=env)
        (quarantine / "objects/info/alternates").write_text(store_path + "\n")
        temporary = dict(env, GIT_INDEX_FILE=str(Path(tmp) / "index"))
        require(git(quarantine, "hash-object", "-t", "blob", "-w", "--stdin",
                    data=proof, env=temporary).strip().decode() == PROOF_BLOB, "Wrong proof blob")
        git(quarantine, "read-tree", PARENT, env=temporary)
        git(quarantine, "update-index", "--add", "--cacheinfo", f"100644,{PROOF_BLOB},{PROOF_PATH}", env=temporary)
        # Blobless clones may omit unrelated unchanged file contents. All tree IDs,
        # the changed proof, its mode, and the recursive whole-tree diff are checked.
        computed = git(quarantine, "write-tree", "--missing-ok", env=temporary).strip().decode()
        require(computed == TREE, "Restored tree differs from the captured candidate tree")
        require(git(quarantine, "hash-object", "-t", "commit", "-w", "--stdin",
                    data=commit, env=temporary).strip().decode() == HEAD, "Wrong commit identity")
        validate_graph(quarantine, temporary)
        proof_subtree = git(quarantine, "rev-parse", f"{TREE}:proofs", env=temporary).strip().decode()
        objects = [("blob", PROOF_BLOB), ("tree", proof_subtree), ("tree", TREE), ("commit", HEAD)]
        # Validate all content before the first destination write. The only
        # mutating destination command is hash-object -w, an idempotent ODB import.
        payloads = []
        for kind, oid in objects:
            payload = git(quarantine, "cat-file", kind, oid, env=temporary)
            require(object_id(kind, payload) == oid, f"Object validation failed for {oid}")
            payloads.append((kind, oid, payload))
        if not verify_only:
            for kind, oid, payload in payloads:
                actual = git(destination, "hash-object", "-t", kind, "-w", "--stdin",
                             data=payload, env=env).strip().decode()
                require(actual == oid, f"Destination object import failed for {oid}")
            validate_graph(destination, env)
            require(git(destination, "cat-file", "blob", PROOF_BLOB, env=env) == proof,
                    "Destination proof bytes differ")
    require(protected_state(destination, env) == initial,
            "HEAD, refs, index, or the working proof changed during the run; inspect concurrent operations")
    return {"operation": "verified_without_destination_writes" if verify_only else "restored_local_git_objects",
            "head": HEAD, "parent": PARENT, "tree": TREE, "source_path": PROOF_PATH,
            "source_sha256": PROOF_SHA256, "objects": [dict(type=k, oid=i) for k, i in objects],
            "refs_and_index_preserved": True, "lean_verdict": None}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("repository", type=Path, help="An existing local clone containing the canonical parent's trees")
    ap.add_argument("--source", type=Path, default=HERE / PROOF_PATH)
    ap.add_argument("--raw-commit", type=Path, default=HERE / "commit.raw")
    ap.add_argument("--verify-only", action="store_true", help="Validate in a temporary repository without importing objects")
    args = ap.parse_args()
    try:
        result = restore(args.repository, args.source, args.raw_commit, args.verify_only)
    except (OSError, ValueError) as error:
        print(str(error), file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
