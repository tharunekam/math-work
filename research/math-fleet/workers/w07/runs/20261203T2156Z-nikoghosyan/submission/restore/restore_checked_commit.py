#!/usr/bin/env python3
"""Install the accepted Nikoghosyan proof commit into a local OMA object database."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


EXPECTED_COMMIT = "a38596dbf8be980d8fd6599bf611e9c8e8fe828a"
EXPECTED_PARENT = "8e7c7ab12b4000afbb3ef2ad95b55d396d937bfd"
EXPECTED_FILE = "Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean"
EXPECTED_PROOF_SHA256 = "a4fd3ccec7374083e529798d718192ffecdf39eb575f6239aa8d61b1f6082fb4"
PACKAGE = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def restore(repo):
    manifest = json.loads((PACKAGE / "manifest.json").read_text(encoding="utf-8"))
    require(manifest["parent"] == EXPECTED_PARENT, "Unexpected parent commit")
    require(manifest["proof_file"] == EXPECTED_FILE and manifest["path"] == "proofs/" + EXPECTED_FILE,
            "Unexpected proof path")
    require(manifest["proof_sha256"] == EXPECTED_PROOF_SHA256, "Unexpected proof identity")
    require(manifest["raw_commit_file"] == "commit.raw", "Unexpected raw object filename")
    proof = (PACKAGE / EXPECTED_FILE).read_bytes()
    raw_commit = (PACKAGE / "commit.raw").read_bytes()
    require(manifest["commit"] == EXPECTED_COMMIT, "Unexpected candidate in manifest")
    require(len(proof) == manifest["proof_bytes"], "Proof size mismatch")
    require(hashlib.sha256(proof).hexdigest() == manifest["proof_sha256"], "Proof SHA-256 mismatch")
    require(hashlib.sha256(raw_commit).hexdigest() == manifest["raw_commit_sha256"], "Raw commit SHA-256 mismatch")

    parent = manifest["parent"]
    proof_path = manifest["path"]
    with tempfile.TemporaryDirectory(prefix="oma-restore-") as temp:
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_INDEX_FILE=str(Path(temp) / "index"), GIT_NO_LAZY_FETCH="1",
                   GIT_NO_REPLACE_OBJECTS="1", GIT_ALLOW_PROTOCOL="", GIT_TERMINAL_PROMPT="0")

        def git(*args, data=None):
            command = ["git", "-C", str(repo), "-c", "core.hooksPath=" + temp,
                       "-c", "core.splitIndex=false", "-c", "core.sparseCheckout=false",
                       "-c", "core.fsmonitor=false", *args]
            result = subprocess.run(command, env=env, input=data, capture_output=True)
            if result.returncode:
                raise ValueError(result.stderr.decode(errors="replace").strip() or "Git command failed")
            return result.stdout

        require(git("rev-parse", "--show-object-format").strip() == b"sha1",
                "The OMA repository must use SHA-1 Git objects")
        require(git("hash-object", "-t", "commit", "--stdin", data=raw_commit).decode().strip() == EXPECTED_COMMIT,
                "Raw commit does not encode the original Git object")
        git("cat-file", "-e", parent + "^{commit}")
        require(git("ls-tree", parent, "--", proof_path) == b"", "Proof path already exists in the parent")
        git("read-tree", parent)
        blob = git("hash-object", "-t", "blob", "--stdin", "-w", data=proof).decode().strip()
        require(blob == manifest["blob"], "Proof Git blob mismatch")
        git("update-index", "--add", "--cacheinfo", "100644," + blob + "," + proof_path)
        # Unchanged upstream blobs can be promised by a blob-filtered clone.
        tree = git("write-tree", "--missing-ok").decode().strip()
        require(tree == manifest["tree"], "Reconstructed tree differs from the accepted candidate")
        commit = git("hash-object", "-t", "commit", "--stdin", "-w", data=raw_commit).decode().strip()
        require(commit == EXPECTED_COMMIT, "Installed commit mismatch")
        require(git("show", "-s", "--format=%T %P", commit).decode().split() == [tree, parent],
                "Commit has an unexpected tree or parent")
        changes = git("diff-tree", "--no-commit-id", "--no-renames", "--name-status", "-r", parent, commit)
        require(changes == ("A\t" + proof_path + "\n").encode(), "Unexpected changed paths")
        require(git("cat-file", "blob", commit + ":" + proof_path) == proof, "Stored proof differs")
    return commit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository", type=Path, help="local OMA Git repository containing the parent commit and trees")
    args = parser.parse_args()
    try:
        print(restore(args.repository.resolve()))
    except (OSError, ValueError, KeyError) as err:
        print("Restore failed:", err, file=sys.stderr)
        sys.exit(1)
