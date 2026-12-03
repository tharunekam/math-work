"""Emit a request only after verifying the reviewed bytes in an immutable Git tree."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DRIVER_SHA256 = "44fb603deb156c432687e857defd9d93b6ff441d31069a7c39a3811431177ce8"
if hashlib.sha256((HERE / "owner_verifier.py").read_bytes()).hexdigest() != DRIVER_SHA256:
    raise ValueError("Owner verifier differs from the reviewed blob")
import owner_verifier as owner

PINS = {
    "source": ("74627e0095b7683c0fbecb351c29a8959c2c1f34",
               "07bbf17545bf6eae331db72729ef3ce0ebe75c16ae4909811fd9f7d85a54af21", 26499),
    "guard": ("e05f6d436f41aa5fb5a2a1f88e964eb1250ec7d4",
              "1fba69f1f67f4fc23b11477a1445cbd0477d64029898c014b78e62963b357ae7", 9400),
}
ASSEMBLED_SHA256 = "3e1c6e1f432e39e12b71a094adc31a8e7de33dde1405c81601f436340ce1b031"
API = "https://api.github.com/repos/" + owner.REPOSITORY + "/git/"


def object_id(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def tree_bytes(entries):
    ordered = sorted(entries, key=lambda e: (e["path"] + ("/" if e["type"] == "tree" else "")).encode())
    return b"".join(e["mode"].lstrip("0").encode() + b" " + e["path"].encode() + b"\0"
                    + bytes.fromhex(e["sha"]) for e in ordered)


def checked_declarations(source, guard):
    suffixes = []
    for role, data in (("source", source), ("guard", guard)):
        blob, digest, offset = PINS[role]
        owner.require(owner.blob_id(data) == blob and owner.digest(data) == digest,
                      "Reviewed " + role + " bytes differ")
        code = owner.stripped_comments(data[offset:].decode("utf-8"))
        suffixes.append(re.findall(r"^theorem ([A-Za-z_][A-Za-z0-9_']*)", code, re.M))
    owner.require(suffixes[0] == suffixes[1] and len(set(suffixes[0])) == len(suffixes[0]) == 22,
                  "Expected 22 matching, ordered names")
    pairs = [{"name": "MathFleetColorCover." + n, "guard_name": "MathFleetColorCoverAudit." + n}
             for n in suffixes[0]]
    assembled, directives = owner.assembled_bytes({"declarations": pairs}, source, guard)
    owner.require(owner.digest(assembled) == ASSEMBLED_SHA256 and len(directives.splitlines()) == 44,
                  "Owner assembly or axiom directives differ")
    return pairs


def github_bytes(commit, refs, read):
    # read takes the canonical GitHub REST endpoint for a single immutable Git object.
    metadata = read(API + "commits/" + commit)
    owner.require(metadata["sha"] == commit and metadata["url"] == API + "commits/" + commit,
                  "Owner source commit lookup differs")
    trees = {}
    checked = {}
    for role, ref in refs.items():
        tree = metadata["tree"]["sha"]
        components = ref["path"].split("/")
        for index, name in enumerate(components):
            if tree not in trees:
                response = read(API + "trees/" + tree)
                owner.require(response["sha"] == tree and response["url"] == API + "trees/" + tree
                              and response["truncated"] is False, "Git tree mismatch or truncation")
                owner.require(object_id("tree", tree_bytes(response["tree"])) == tree, "Wrong Git tree bytes")
                trees[tree] = {entry["path"]: entry for entry in response["tree"]}
            entry = trees[tree][name]
            if index + 1 < len(components):
                owner.require(entry["type"] == "tree" and entry["mode"] == "040000", "Invalid parent tree")
                tree = entry["sha"]
        owner.require(entry["type"] == "blob" and entry["sha"] == ref["git_blob"], "Wrong committed blob")
        response = read(API + "blobs/" + entry["sha"])
        owner.require(response["sha"] == entry["sha"] and response["encoding"] == "base64", "Git blob mismatch")
        data = base64.b64decode("".join(response["content"].split()), validate=True)
        limit = owner.MAX_SOURCE_BYTES if role == "source" else owner.MAX_GUARD_BYTES
        owner.verify_blob(ref, data, entry["mode"], entry["sha"], limit)
        checked[role] = data
    return checked


def generate(args):
    owner.require(owner.valid_hex(args.commit, 40), "A full lowercase source commit is required")
    refs = {role: {"commit": args.commit, "path": getattr(args, role + "_path"),
                   "git_blob": values[0], "sha256": values[1]} for role, values in PINS.items()}
    for ref in refs.values():
        owner.validate_ref(ref)
    if args.repo:
        owner.SOURCE = Path(args.repo).resolve()
        actual = owner.git(owner.SOURCE, "rev-parse", "--verify", args.commit + "^{commit}").stdout.decode().strip()
        owner.require(actual == args.commit, "Local repository lacks this exact commit")
        data = {role: owner.fetch_blob(ref, owner.MAX_SOURCE_BYTES if role == "source" else owner.MAX_GUARD_BYTES)
                for role, ref in refs.items()}
    else:
        if args.github_reads:
            record = owner.read_json(args.github_reads)
            raw = base64.b64decode(record["_raw_commit_base64"], validate=True)
            read = record.__getitem__
            root = read(API + "commits/" + args.commit)["tree"]["sha"]
            owner.require(object_id("commit", raw) == args.commit and raw.splitlines()[0] == b"tree " + root.encode(),
                          "Commit bytes do not bind the supplied SHA to this root tree")
        else:
            def read(url):
                path = url.removeprefix("https://api.github.com/")
                env = dict(os.environ, GH_PROMPT_DISABLED="1")
                return json.loads(subprocess.check_output(["gh", "api", "--hostname", "github.com", path], env=env))
        data = github_bytes(args.commit, refs, read)
    pairs = checked_declarations(data["source"], data["guard"])
    req = {"schema_version": 1, "request_id": args.request_id, "purpose": "kernel_helper",
           "source_repository": owner.REPOSITORY,
           "helpers": [{"id": "color-cover", **refs, "declarations": pairs}]}
    raw = (json.dumps(req, indent=2) + "\n").encode()
    owner.validate_request(raw)
    return raw


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group()
    inputs.add_argument("--repo", help="Local owner repository with the immutable commit")
    inputs.add_argument("--github-reads", help="Saved canonical GitHub GET responses for this owner commit")
    parser.add_argument("--commit", required=True)
    parser.add_argument("--source-path", required=True)
    parser.add_argument("--guard-path", required=True)
    parser.add_argument("--request-id", default="w02-finite-minimum-cover-recurrence")
    try:
        sys.stdout.buffer.write(generate(parser.parse_args()))
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, "Cannot generate the request: " + str(error) + "\n")
