"""Reconstruct a native, five-file Git bundle against an immutable upstream base."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
OUTPUT = Path.cwd()
BASE = "799a5e21cd6deccd5c21029799dce36002850530"
TREE = "34cae4dba3f83aa6878e46721afd8089091447ac"
COMMIT = "c9f0958a3bbbb0ba8799dd83431fc3557a7d8304"
BRANCH = "refs/heads/submit/w100-midpoint-first-five"
PATCH_SHA256 = "967f2085c679038f99798f5c8ebb1d75b491dc43f0de7511f73947acd68d404d"
AUTHOR = "Tharun <87104995+tharunekam@users.noreply.github.com> 1796719207 -0600"
MESSAGE = "Stage W100 first five midpoint proofs and reductions"


def git(repo, *args, data=None):
    return subprocess.run(
        ["git", "-C", str(repo), *args], input=data, stdout=subprocess.PIPE,
        check=True, timeout=240,
    ).stdout


def object_entries(repo, tree):
    rows = {}
    for entry in git(repo, "ls-tree", "-z", tree).split(b"\x00"):
        if entry:
            header, path = entry.split(b"\t", 1)
            rows[path] = header
    return rows


def changed_tree(repo, old_tree, additions, require_existing):
    rows = object_entries(repo, old_tree)
    for name, header in additions.items():
        if (name in rows) != require_existing:
            raise ValueError(f"Unexpected prior tree entry: {name!r}")
        rows[name] = header
    data = b"".join(header + b"\t" + name + b"\x00" for name, header in rows.items())
    return git(repo, "mktree", "--missing", "-z", data=data).decode().strip()


def main():
    packet = json.loads((HERE / "packet.json").read_text())
    patch = (HERE / "w100-first-five.patch").read_bytes()
    assert hashlib.sha256(patch).hexdigest() == PATCH_SHA256
    with tempfile.TemporaryDirectory() as temporary:
        repo = Path(temporary)
        git(repo, "init", "-q")
        git(repo, "remote", "add", "origin", "https://github.com/lefttosolve2/open-math-agents.git")
        git(repo, "config", "remote.origin.promisor", "true")
        git(repo, "config", "remote.origin.partialclonefilter", "tree:0")
        git(repo, "-c", "protocol.version=2", "fetch", "--no-tags", "--depth=1", "--filter=tree:0", "origin", BASE)
        git(repo, "update-ref", "refs/heads/prerequisite", BASE)
        git(repo, "read-tree", "--empty")
        git(repo, "apply", "--cached", "--whitespace=nowarn", "-", data=patch)
        small_tree = git(repo, "write-tree").decode().strip()
        dir_changes = {}
        objects = []
        for row in packet["firstWave"]:
            path = row["path"]
            blob = git(repo, "rev-parse", small_tree + ":" + path).decode().strip()
            assert blob == row["blob"]
            content = git(repo, "cat-file", "blob", blob)
            assert len(content) == row["bytes"]
            assert hashlib.sha256(content).hexdigest() == row["sha256"]
            folder, name = path.split("/")
            dir_changes.setdefault(folder, {})[name.encode()] = ("100644 blob " + blob).encode()
            objects.append(blob)
        root_changes = {}
        for folder, changes in dir_changes.items():
            new = changed_tree(repo, BASE + ":" + folder, changes, False)
            objects.append(new)
            root_changes[folder.encode()] = ("040000 tree " + new).encode()
        tree = changed_tree(repo, BASE + "^{tree}", root_changes, True)
        assert tree == TREE
        objects.append(tree)
        raw = f"tree {tree}\nparent {BASE}\nauthor {AUTHOR}\ncommitter {AUTHOR}\n\n{MESSAGE}".encode()
        commit = git(repo, "hash-object", "-t", "commit", "-w", "--stdin", data=raw).decode().strip()
        assert commit == COMMIT
        objects.append(commit)
        assert len(set(objects)) == 9
        pack = git(repo, "pack-objects", "--stdout", data=("\n".join(objects) + "\n").encode())
        header = f"# v2 git bundle\n-{BASE} Canonical upstream prerequisite\n{commit} {BRANCH}\n\n".encode()
        bundle = OUTPUT / "w100-midpoint-first-five.bundle"
        bundle.write_bytes(header + pack)
        git(repo, "bundle", "verify", str(bundle))
        listed = git(repo, "bundle", "list-heads", str(bundle)).decode().split()
        assert listed == [COMMIT, BRANCH]
        print(json.dumps({"base": BASE, "tree": tree, "commit": commit, "objects": len(objects),
                          "files": len(packet["firstWave"]), "bundleBytes": bundle.stat().st_size,
                          "bundleSHA256": hashlib.sha256(bundle.read_bytes()).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
