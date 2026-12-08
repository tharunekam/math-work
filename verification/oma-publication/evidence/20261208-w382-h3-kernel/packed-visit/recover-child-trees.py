"""Save the exact fork tree and assemble the two source-bound reductions locally."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess

OWNER = Path("original-children")
ROOT = "research/math-fleet/workers/w9061598/runs/13313-39937"
MANIFEST = OWNER / ROOT / "verification/child-residue-windows/inputs.json"
BASE = "88e7b147bd2843827482571ff9ade056993b7c25"
BASE_TOP = "3a9a49852398919901290d9ba5faa8dc2abeae30"
BASE_REDUCTIONS = "f4240d48827afb90b4005263d545f51c981061f4"
OUT = Path("child-tree-objects")
REPO = Path(os.environ["RUNNER_TEMP"]) / "w9061598-tree.git"


def git(*args, data=None):
    return subprocess.check_output(["git", "-C", str(REPO), *args], input=data, timeout=150)


def oid(*args, data=None):
    return git(*args, data=data).decode("ascii").strip()


def entries(tree):
    result = {}
    for record in git("ls-tree", "-z", tree).split(b"\0"):
        if not record:
            continue
        header, name = record.split(b"\t", 1)
        if name in result:
            raise ValueError("duplicate Git tree entry")
        result[name] = header
    return result


def new_tree(items):
    records = [header + b"\t" + name + b"\0" for name, header in items.items()]
    return oid("mktree", "-z", "--missing", data=b"".join(records))


def main():
    m = json.loads(MANIFEST.read_text(encoding="utf8"))
    assert m["canonical"] == BASE and len(m["candidates"]) == 2
    OUT.mkdir()
    subprocess.run(["git", "init", "--bare", "-q", str(REPO)], check=True)
    git("remote", "add", "origin", "https://github.com/tharunekam/open-math-agents.git")
    fetch = ("-c", "protocol.version=2", "fetch", "--quiet", "--depth=1", "--filter=blob:none",
             "--no-tags", "--no-recurse-submodules", "origin")
    try:
        git(*fetch, BASE)
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        advertised = git("ls-remote", "--heads", "origin").decode("ascii")
        named = [line.split()[1] for line in advertised.splitlines()
                 if len(line.split()) == 2 and line.split()[0] == BASE]
        if not named:
            raise
        git(*fetch, named[0])
    assert oid("rev-parse", "FETCH_HEAD") == BASE
    assert oid("rev-parse", BASE + "^{tree}") == BASE_TOP
    assert oid("rev-parse", BASE + ":reductions") == BASE_REDUCTIONS
    raw = git("cat-file", "tree", BASE_REDUCTIONS)
    assert oid("hash-object", "-t", "tree", "--stdin", data=raw) == BASE_REDUCTIONS
    (OUT / "base-reductions.tree.gz").write_bytes(gzip.compress(raw, mtime=0))
    listing_z = git("ls-tree", "-z", BASE_REDUCTIONS)
    (OUT / "base-reductions.ls-tree-z.gz").write_bytes(gzip.compress(listing_z, mtime=0))
    all_entries = entries(BASE_REDUCTIONS)
    base_size = len(all_entries)
    assert new_tree(all_entries) == BASE_REDUCTIONS
    added = []
    for source, target, digest in m["candidates"]:
        expected_oid = m["candidateGitBlobs"][Path(source).name]
        assert Path(target).parent.as_posix() == "reductions"
        name = Path(target).name.encode("utf8")
        assert name not in all_entries
        content = (OWNER / source).read_bytes()
        assert hashlib.sha256(content).hexdigest() == digest
        actual = oid("hash-object", "-w", "--stdin", data=content)
        assert actual == expected_oid
        all_entries[name] = b"100644 blob " + actual.encode("ascii")
        added.append({"path":target, "blob":actual, "sha256":digest})
    child_reductions = new_tree(all_entries)
    top = entries(BASE_TOP)
    assert top[b"reductions"] == b"040000 tree " + BASE_REDUCTIONS.encode("ascii")
    top[b"reductions"] = b"040000 tree " + child_reductions.encode("ascii")
    child_root = new_tree(top)
    changed = git("diff-tree","--no-commit-id","--no-renames","--name-only","-r",BASE_TOP,child_root).decode().splitlines()
    assert set(changed) == {x["path"] for x in added}
    pack_objects = [x["blob"] for x in added] + [child_reductions,child_root]
    archive = git("pack-objects","--stdout",data=("\n".join(pack_objects)+"\n").encode("ascii"))
    (OUT / "two-child-git-objects.pack").write_bytes(archive)
    result = {"base":BASE,"base_tree":BASE_TOP,"base_reductions":BASE_REDUCTIONS,
              "base_reduction_entries":base_size,"combined_reductions_tree":child_reductions,
              "combined_root_tree":child_root,"new_objects":pack_objects,"changed":added,
              "pack_sha256":hashlib.sha256(archive).hexdigest(),"remote_writes":0}
    (OUT / "summary.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf8")
    print("W9061598_VERIFIED_CHILD_TREE",json.dumps(result,sort_keys=True),flush=True)


if __name__ == "__main__":
    main()
