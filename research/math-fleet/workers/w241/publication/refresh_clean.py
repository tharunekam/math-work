"""Construct a clean W241 submission on a freshly fetched canonical commit."""
from collections import defaultdict
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
READY = HERE.parent / "split" / "ready"


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "--no-lazy-fetch", "-C", repo, *args], input=data)


def oid(repo, *args, data=None):
    return git(repo, *args, data=data).decode().strip()


def rebuild_tree(repo, original, changes):
    # mktree --missing retains untouched objects in a partial clone.
    entries = {}
    for item in git(repo, "ls-tree", "-z", original).split(b"\0"):
        if item:
            description, name = item.split(b"\t", 1)
            entries[name.decode()] = description
    entries.update(changes)
    encoded = b"".join(value + b"\t" + key.encode() + b"\0" for key, value in entries.items())
    return oid(repo, "mktree", "-z", "--missing", data=encoded)


def build(repo, base, destination):
    first = json.loads((HERE / "clean.json").read_bytes())
    manifest = json.loads((READY / "manifest.json").read_bytes())
    rows = manifest["reductions"] + manifest["proofs"]
    if [r["path"] for r in rows] != list(first["files"]):
        raise ValueError("worker manifest differs from the original five-file commit")
    fingerprints = {}
    for name in ["tools", "data/catalog.json", first["prerequisite"]]:
        original = oid(repo, "rev-parse", first["base"] + ":" + name)
        current = oid(repo, "rev-parse", base + ":" + name)
        if name == first["prerequisite"] and original != current:
            raise ValueError("compare the updated upstream H2 declaration before using this assembly")
        fingerprints[name] = {"primary": original, "clean": current}
    paths = sorted(first["files"])
    direct = "proofs/" + first["problem"] + ".lean"
    if git(repo, "ls-tree", base, "--", direct):
        raise ValueError("canonical main now has a direct proof for this H2 step")
    if git(repo, "ls-tree", base, "--", *paths):
        raise ValueError("at least one requested path already exists on canonical main")
    directories = defaultdict(dict)
    for path, record in first["files"].items():
        raw = (READY / path).read_bytes()
        blob = oid(repo, "hash-object", "-w", "--stdin", data=raw)
        if blob != record["blob"] or hashlib.sha256(raw).hexdigest() != record["sha256"] or len(raw) != record["bytes"]:
            raise ValueError("verified source no longer matches original: " + path)
        folder, name = path.split("/")
        directories[folder][name] = ("100644 blob " + blob).encode()
    updates = {}
    for folder, changes in directories.items():
        subtree = rebuild_tree(repo, base + ":" + folder, changes)
        updates[folder] = ("040000 tree " + subtree).encode()
    tree = rebuild_tree(repo, base, updates)
    message = "Prove the Erdős 107 H2 signotope case using four verified finite certificates"
    head = oid(repo, "commit-tree", tree, "-p", base, "-m", message)
    diff = git(repo, "diff", "--name-status", "--no-renames", base, head).decode().splitlines()
    if diff != ["A\t" + path for path in paths]:
        raise ValueError("clean commit contains additional or missing changes")
    contents = git(repo, "cat-file", "commit", head)
    pack = git(repo, "pack-objects", "--quiet", "--stdout", "--thin", "--revs",
               data=(head + "\n^" + base + "\n").encode())
    meta = dict(first, base=base, tree=tree, head=head, branch="batch/w241-erdos107-h2-four-cases-" + base[:8],
                pack_bytes=len(pack), pack_sha256=hashlib.sha256(pack).hexdigest())
    destination.mkdir(parents=True, exist_ok=False)
    (destination / "clean.json").write_text(json.dumps(meta, indent=2) + "\n")
    (destination / "commit.raw").write_bytes(contents)
    (destination / "submission.pack").write_bytes(pack)
    provenance = {"base": base, "original_base": first["base"], "canonical_objects": fingerprints,
                  "five_new_paths": paths, "head": head, "tree": tree, "diff": diff}
    (destination / "base-audit.json").write_text(json.dumps(provenance, indent=2) + "\n")
    print(head, tree, len(pack), meta["pack_sha256"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path)
    parser.add_argument("canonical_commit")
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    build(args.upstream, args.canonical_commit, args.destination)
