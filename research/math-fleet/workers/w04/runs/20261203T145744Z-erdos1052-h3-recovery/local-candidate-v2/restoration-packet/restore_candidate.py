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
BASE = "fc3b32490b13830828225e2c908b8b77b3d5c074"
BASE_ROOT = "0a0fb5601f9d0209f7c8a5925691fc1c2a554fa8"
BASE_PROOFS = "49fc6b03bd353b3def57165ea3eadf6763ea0443"
BLOB = "842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf"
PROOFS = "bd2d3a1277b5c9645d36135f75f3f96eca3bd243"
TREE = "7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a"
HEAD = "c70e934a2b4605746b8c467079ff16b3a13d48e2"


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

    proof = (HERE / "proof.lean").read_bytes()
    commit = (HERE / "commit.raw").read_bytes()
    require(hashlib.sha256(proof).hexdigest() ==
            "c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360", "proof changed")
    require(hashlib.sha256(commit).hexdigest() ==
            "4f2a6c6310009c660d94cbd826f648abe4899a83599fce138741ec4ad5dc4a15", "commit changed")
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
