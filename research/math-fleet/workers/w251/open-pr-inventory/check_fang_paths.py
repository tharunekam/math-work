#!/usr/bin/env python3
"""Offline native-Git tests for verify_fang_paths.py.

python3 -I check_fang_paths.py W68_CHECKOUT verify_empty_paths.py verify_fang_paths.py
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run(checkout, guard, fang, repo):
    subprocess.run(["git", "init", "--bare", "--quiet", str(repo)], check=True)
    os.environ.update(GIT_AUTHOR_NAME="Test", GIT_AUTHOR_EMAIL="test@example.invalid",
                      GIT_COMMITTER_NAME="Test", GIT_COMMITTER_EMAIL="test@example.invalid",
                      GIT_AUTHOR_DATE="2000-01-01T00:00:00Z", GIT_COMMITTER_DATE="2000-01-01T00:00:00Z",
                      GIT_NO_REPLACE_OBJECTS="1", GIT_GRAFT_FILE=os.devnull, GIT_NO_LAZY_FETCH="1")
    def git(*args, data=b""):
        return guard.git(repo, *args, stdin=data).decode("ascii").strip()
    def tree(items):
        data = "".join(f"{mode} {kind} {oid}\t{name}\n" for name,mode,kind,oid in items)
        return git("mktree", data=data.encode())
    def commit(oid, label, parent=None):
        parents = ["-p", parent] if parent else []
        return git("commit-tree", oid, *parents, "-m", label)
    def root(proofs, note):
        return tree([("proofs","040000","tree",proofs),("note","100644","blob",note)])
    x = git("hash-object", "-w", "--stdin", data=b"before\n")
    y = git("hash-object", "-w", "--stdin", data=b"after\n")
    n1, n2 = fang.FILES
    p1, p2 = fang.PATHS
    old = tree([(n1,"100644","blob",x)])
    changed = tree([(n2,"100644","blob",y)])
    chmod = tree([(n1,"100755","blob",x)])
    initial = root(old,x)
    common = commit(initial,"common")
    base = commit(root(changed,y),"independent base edit",common)
    audit = guard.load_auditor(checkout)
    dirs = fang.Directories(guard,repo,False)
    def compare(label, oid):
        head = commit(oid,label,common)
        item = fang.compare(guard,audit,repo,dirs,(1,base,head))
        assert item["merge_base"] == common
        return item["paths"]
    # Base and feature have the same final two files, but their three-dot diff
    # against their unique common ancestor is a removal and an addition.
    diff = compare("independent feature edit",root(changed,y))
    assert diff[p1] == {"state":"removed","before":{"mode":"100644","oid":x},"after":None}
    assert diff[p2] == {"state":"added","before":None,"after":{"mode":"100644","oid":y}}
    shared = compare("only unrelated change",root(old,y))
    assert all(v == {"state":"unchanged","reason":"identical proofs directory entry"} for v in shared.values())
    reverted = compare("tree restored",initial)
    assert all(v == {"state":"unchanged","reason":"identical root tree"} for v in reverted.values())
    permission = compare("permission change",root(chmod,y))
    assert permission[p1] == {"state":"modified","before":{"mode":"100644","oid":x},
                              "after":{"mode":"100755","oid":x}}
    assert permission[p2] == {"state":"unchanged","before":None,"after":None}
    nondirectory = compare("replace directory with blob",tree([("proofs","100644","blob",y)]))
    assert nondirectory[p1]["state"] == "removed" and nondirectory[p2]["state"] == "unchanged"
    missing = fang.compare(guard,audit,repo,dirs,(2,base,"f"*40))["paths"]
    assert all(v["state"] == "unresolved" for v in missing.values())
    return {"complete":True,"scenarios":["three_dot_add_and_remove_despite_equal_tips","same_proofs_directory",
            "same_root_tree","executable_mode_change","non_directory_prefix","missing_history"],
            "directories_cached":len(dirs.cache)}


if __name__ == "__main__":
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    guard = load("guard",Path(sys.argv[2]))
    fang = load("fang",Path(sys.argv[3]))
    with tempfile.TemporaryDirectory() as directory:
        result = run(Path(sys.argv[1]),guard,fang,Path(directory)/"fixture.git")
    print(json.dumps(result,sort_keys=True))
