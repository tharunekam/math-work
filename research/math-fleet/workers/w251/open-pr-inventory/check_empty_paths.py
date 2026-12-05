#!/usr/bin/env python3
"""Exercise the zero-path filter on a temporary native Git graph. No network use.

Run: python3 -I check_empty_paths.py AUDITOR_CHECKOUT verify_empty_paths.py
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace


def fixture(guard, checkout, top):
    repo = top / "test.git"
    subprocess.run(["git", "init", "--bare", "--quiet", str(repo)], check=True)
    os.environ.update(GIT_AUTHOR_NAME="Test", GIT_AUTHOR_EMAIL="test@example.invalid",
                      GIT_COMMITTER_NAME="Test", GIT_COMMITTER_EMAIL="test@example.invalid",
                      GIT_AUTHOR_DATE="2000-01-01T00:00:00Z", GIT_COMMITTER_DATE="2000-01-01T00:00:00Z")

    def git(*args, data=b""):
        return guard.git(repo, *args, stdin=data).decode("ascii").strip()

    def make_tree(value):
        blob = git("hash-object", "-w", "--stdin", data=value.encode())
        return git("mktree", data=f"100644 blob {blob}\tvalue.txt\n".encode())

    def commit(tree, message, *parents):
        argv = [arg for parent in parents for arg in ("-p", parent)]
        return git("commit-tree", tree, *argv, "-m", message)

    initial, changed = make_tree("initial\n"), make_tree("independent edit\n")
    root = commit(initial, "root")
    base = commit(changed, "applied on main", root)
    feature = commit(changed, "applied independently on feature", root)
    reverted = commit(initial, "reverted feature edit", feature)
    first_merge = commit(changed, "first merge", base, feature)
    second_merge = commit(changed, "second merge", feature, base)
    missing = "f" * 40
    inputs = {1:(base, reverted), 2:(base, feature), 3:(base, missing),
              4:(first_merge, second_merge), 5:(root, base), 6:(feature, reverted)}
    source = top / "raw"
    source.mkdir()
    def write(name, items):
        with guard.gz_writer(source / name) as stream:
            for item in items:
                guard.write_row(stream, item)
    write("current-roster.jsonl.gz", [
        {"number":n, "baseRefOid":b, "headRefOid":h} for n,(b,h) in inputs.items()])
    write("current-paths.jsonl.gz", [
        {"pr":n, "base":b, "head":h, "changed":int(n==5), "paths":["value.txt"] if n==5 else []}
        for n,(b,h) in inputs.items() if n != 6])
    write("unresolved.jsonl.gz", [{"pr":6, "base":feature, "head":reverted, "reason":"existing gap"}])
    summary = {"run":"fixture", "membership_scan_finished":True, "listed":6, "verified":5, "unresolved":1,
               "sha256":{name:guard.digest(source / name) for name in guard.INPUTS}}
    (source / "summary.json").write_text(json.dumps(summary))
    out = top / "verified"
    result = guard.run(SimpleNamespace(auditor_checkout=checkout, source=source, output=out,
                                       repo=repo, fetch=False, minutes=2))
    receipt = {r["pr"]:r for r in guard.rows(out / "zero-tree-certificates.jsonl.gz")}
    assert result["verified"] == 2 and result["unresolved"] == 4
    assert result["complete_for_listed_versions"] is False
    assert {r["pr"] for r in guard.rows(out / "verified-paths.jsonl.gz")} == {1,5}
    assert {r["pr"] for r in guard.rows(out / "unresolved.jsonl.gz")} == {2,3,4,6}
    assert receipt[1]["disposition"] == "verified_empty" and receipt[1]["merge_base"] == root
    assert receipt[1]["merge_base_tree"] == receipt[1]["head_tree"] == initial
    # The two branch-tip trees match. Their true three-dot comparison is nonempty.
    assert guard.commit_tree(repo, base) == guard.commit_tree(repo, feature) == changed
    assert receipt[2]["disposition"] == "different_trees" and receipt[2]["merge_base"] == root
    assert receipt[2]["merge_base_tree"] == initial and receipt[2]["head_tree"] == changed
    assert receipt[3]["disposition"] == "unavailable"
    assert set(git("merge-base", "--all", first_merge, second_merge).splitlines()) == {base,feature}
    assert receipt[4]["disposition"] == "unavailable"
    # Real Git shallow boundary: suppress the parent link of the feature commit.
    (repo / "shallow").write_text(feature + "\n")
    assert git("rev-parse", "--is-shallow-repository") == "true"
    shallow = guard.inspect_empty(guard.load_auditor(checkout), repo, (7,base,reverted))
    assert shallow["disposition"] == "unavailable" and "shallow" in shallow["reason"]
    return {"changed_then_reverted":"verified_empty", "equal_tips_independent_edits":"different_trees",
            "missing_commit":"unavailable", "multiple_best_bases":"unavailable", "shallow":"unavailable",
            "preserved_nonempty":1, "preserved_raw_gap":1, "partition_sha256":result["sha256"]}


def main():
    ps = argparse.ArgumentParser(description=__doc__)
    ps.add_argument("auditor_checkout", type=Path)
    ps.add_argument("guard", type=Path)
    args = ps.parse_args()
    spec = importlib.util.spec_from_file_location("empty_guard", args.guard)
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    with tempfile.TemporaryDirectory() as tmp:
        result = fixture(guard, args.auditor_checkout, Path(tmp))
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
