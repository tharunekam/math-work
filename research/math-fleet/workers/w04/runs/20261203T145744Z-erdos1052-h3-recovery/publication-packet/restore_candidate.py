#!/usr/bin/env python3
"""Restore the pinned local Git objects. Only the parent's root and proofs trees are needed."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
FILE = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean"
BASE = "b580ac3369b1bdf1d8c0606ac8365817d646aa72"
BASE_ROOT = "d51fba343044fc6244149e4fb2e8b0ee1048ffc0"
BASE_PROOFS = "34b1d8ac65ff6bb44d1df7adadbe9230bb994bc6"
BLOB = "842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf"
PROOFS = "15571f3d74abecbeead20e819fb8cc44e430bac8"
TREE = "9879d24a131ea90c20462e3663897afcd31b7d2d"
HEAD = "b83912ab83aefeb9ba89d40977a37cfcef6e4d66"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def restore(repository):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_NO_LAZY_FETCH="1", GIT_NO_REPLACE_OBJECTS="1", GIT_OPTIONAL_LOCKS="0")

    def git(*args, data=None):
        cmd = ["git", "-C", str(repository), "-c", "protocol.allow=never", *args]
        return subprocess.run(cmd, env=env, input=data, capture_output=True, check=True).stdout

    def text(*args, data=None):
        return git(*args, data=data).decode("ascii").strip()

    def checked_write(kind, raw, expected):
        require(text("hash-object", "-t", kind, "--stdin", data=raw) == expected,
                "packet " + kind + " hash differs")
        require(text("hash-object", "-w", "-t", kind, "--stdin", data=raw) == expected,
                "writing " + kind + " failed")

    def write_tree(rows, expected):
        actual = text("mktree", "-z", "--missing", data=b"\0".join(rows) + b"\0")
        require(actual == expected, "reconstructed tree differs")

    proof = (HERE / "proofs" / FILE).read_bytes()
    commit = (HERE / "commit.raw").read_bytes()
    require(hashlib.sha256(proof).hexdigest() ==
            "c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360", "proof changed")
    require(hashlib.sha256(commit).hexdigest() ==
            "0774e7bf49446edf52443054214daab0281714c6fb4f5acd5df0c15a5df44c71", "commit changed")
    require(text("rev-parse", "--show-object-format") == "sha1", "requires SHA-1 Git objects")
    require(text("rev-parse", BASE + "^{tree}", BASE + ":proofs").splitlines() ==
            [BASE_ROOT, BASE_PROOFS], "clone lacks the exact base and its trees")

    proof_rows = git("ls-tree", "-z", BASE_PROOFS).split(b"\0")[:-1]
    root_rows = git("ls-tree", "-z", BASE_ROOT).split(b"\0")[:-1]
    require(all(row.partition(b"\t")[2] != FILE.encode() for row in proof_rows),
            "base already contains the proposed path")
    old = f"040000 tree {BASE_PROOFS}\tproofs".encode()
    require(root_rows.count(old) == 1, "parent proofs subtree differs")
    root_rows[root_rows.index(old)] = f"040000 tree {PROOFS}\tproofs".encode()

    checked_write("blob", proof, BLOB)
    proof_rows.append(f"100644 blob {BLOB}\t{FILE}".encode())
    write_tree(proof_rows, PROOFS)
    write_tree(root_rows, TREE)
    checked_write("commit", commit, HEAD)
    require(text("rev-parse", HEAD + "^", HEAD + "^{tree}", HEAD + ":proofs",
                 HEAD + ":proofs/" + FILE).splitlines() == [BASE, TREE, PROOFS, BLOB],
            "restored commit links differ")
    delta = text("diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", BASE, HEAD)
    require(delta == "A\tproofs/" + FILE, "delta differs from the single expected addition")
    return {"commit": HEAD, "parent": BASE, "root_tree": TREE, "proofs_tree": PROOFS,
            "proof_blob": BLOB, "delta": delta}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path)
    try:
        print(json.dumps(restore(parser.parse_args().repository), indent=2))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"Restoration stopped: {exc}\n")
