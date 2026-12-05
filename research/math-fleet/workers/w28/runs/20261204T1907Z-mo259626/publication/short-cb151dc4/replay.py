#!/usr/bin/env python3
"""Verify the MO 259626 candidate from its armored Git bundle.

Run: python3 replay.py /path/to/canonical/repository
The canonical repository must already contain the base commit and both base
trees. Git writes all replay objects and the temporary base ref in a new
temporary repository. The archived proof bytes are carried by the bundle.
"""
import argparse
import base64
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile

BASE = "cb151dc4c59778f93d1616d2876f36655f85e5d8"
BASE_TREE = "86b45ec44ec999af5c134bc806ac3e894df4d8fd"
BASE_PROOFS = "7f7ca126d339c9be42550628cc4c468923cfd59a"
COMMIT = "f740e8db9a159c5febde2be65a992f77be6a1707"
TREE = "bc7255541b71005fbdae2fe2a1382578c8f398b1"
PROOFS = "acd238b166641b2285566bb4a7f89cfe9405af72"
BLOB = "725d46fe1bda6bf9685d0ac3b6c2dad078c4a71a"
SOURCE_SHA256 = "1e2deabe7aa9172d46c3d840e82176682355a14fb470879282c6768664243820"
BUNDLE_SHA256 = "5ef8c580e7e1d525c4b9c1a53e0455f7dd42245f7c1f0d039f4a4c1283882fe7"
PATH = "proofs/mo-259626.lean"
REF = "refs/heads/mo-259626-short"
SUBJECT = "Simplify the local distribution and value gaps proof for MO 259626"
AUTHOR = "Tharun"
EMAIL = "87104995+tharunekam@users.noreply.github.com"
DATE = "2026-12-05T18:56:00+00:00"


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def git(repo, *args, data=None, extra_env=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1",
               GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1",
               GIT_TERMINAL_PROMPT="0", LC_ALL="C")
    if extra_env:
        env.update(extra_env)
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data, env=env)


def write_tree(repo, base, name, mode, kind, oid, replace):
    rows = git(repo, "ls-tree", "-z", base).split(b"\0")
    require(rows.pop() == b"", "invalid ls-tree terminator")
    keep = [row for row in rows if row.split(b"\t", 1)[1] != name]
    require(len(rows) - len(keep) == int(replace), "unexpected base entry count")
    keep.append(f"{mode} {kind} {oid}\t".encode("ascii") + name)
    # mktree sorts its input. Only the two changed trees must be hydrated.
    return git(repo, "mktree", "--missing", "-z",
               data=b"\0".join(keep) + b"\0").decode("ascii").strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canonical_repository", type=Path)
    parser.add_argument("--armor", type=Path,
                        default=Path(__file__).with_name("mo-259626.bundle.b64"))
    args = parser.parse_args()
    bundle = base64.b64decode(b"".join(args.armor.read_bytes().split()), validate=True)
    require(len(bundle) == 17179 and hashlib.sha256(bundle).hexdigest() == BUNDLE_SHA256,
            "wrong bundle bytes")
    canonical = args.canonical_repository.resolve(strict=True)
    objects = git(canonical, "rev-parse", "--path-format=absolute", "--git-path", "objects")
    objects = os.fsdecode(objects.rstrip(b"\n"))
    require("\n" not in objects and Path(objects).is_dir(), "invalid base object directory")

    with tempfile.TemporaryDirectory(prefix="mo-259626-replay-") as directory:
        temp = Path(directory)
        receiver = temp / "receiver.git"
        git(temp, "init", "--quiet", "--bare", "--object-format=sha1", str(receiver))
        (receiver / "objects/info/alternates").write_text(objects + "\n")
        # Only this prerequisite and its trees are required for the incremental packet.
        # The alternate can itself be a depth-one canonical checkout.
        (receiver / "shallow").write_text(BASE + "\n", encoding="ascii")
        require(git(receiver, "rev-parse", BASE + "^{tree}").decode().strip() == BASE_TREE,
                "incorrect base root tree")
        require(git(receiver, "rev-parse", BASE + ":proofs").decode().strip() == BASE_PROOFS,
                "incorrect base proofs tree")
        git(receiver, "cat-file", "-e", BASE_PROOFS)
        git(receiver, "update-ref", "refs/heads/input-base", BASE)
        filename = temp / "mo-259626.bundle"
        filename.write_bytes(bundle)
        heads = git(receiver, "bundle", "list-heads", str(filename)).decode("ascii").splitlines()
        require(heads == [f"{COMMIT} {REF}"], "unexpected advertised refs")
        git(receiver, "bundle", "verify", str(filename))
        git(receiver, "bundle", "unbundle", str(filename))

        proof = git(receiver, "cat-file", "blob", COMMIT + ":" + PATH)
        require(len(proof) == 15324 and hashlib.sha256(proof).hexdigest() == SOURCE_SHA256,
                "proof size or SHA-256 mismatch")
        blob = git(receiver, "hash-object", "-w", "--stdin", data=proof).decode().strip()
        require(blob == BLOB, "proof Git object mismatch")
        proofs = write_tree(receiver, BASE_PROOFS, b"mo-259626.lean", "100644", "blob", blob, False)
        require(proofs == PROOFS, "reconstructed proofs tree mismatch")
        tree = write_tree(receiver, BASE_TREE, b"proofs", "040000", "tree", proofs, True)
        require(tree == TREE, "reconstructed root tree mismatch")
        ident = {"GIT_AUTHOR_NAME": AUTHOR, "GIT_COMMITTER_NAME": AUTHOR,
                 "GIT_AUTHOR_EMAIL": EMAIL, "GIT_COMMITTER_EMAIL": EMAIL,
                 "GIT_AUTHOR_DATE": DATE, "GIT_COMMITTER_DATE": DATE}
        commit = git(receiver, "commit-tree", tree, "-p", BASE, "-F", "-",
                     data=(SUBJECT + "\n").encode("utf-8"), extra_env=ident).decode().strip()
        require(commit == COMMIT, "reconstructed commit mismatch")
        diff = git(receiver, "diff-tree", "--no-commit-id", "--name-status", "--no-renames",
                   "-r", BASE, COMMIT).decode("ascii").splitlines()
        require(diff == ["A\t" + PATH], "candidate must add exactly the registered proof")
        print(f"PASS {COMMIT}\nA {PATH}\n{SOURCE_SHA256}  {PATH}")


if __name__ == "__main__":
    main()
