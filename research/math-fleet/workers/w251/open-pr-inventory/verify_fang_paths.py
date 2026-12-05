#!/usr/bin/env python3
"""Compare exactly two Fang proof paths on selected unresolved PRs. No full PR file listing.

Usage: python3 -I verify_fang_paths.py GUARD.py W68_CHECKOUT GUARD_OUTPUT COMMITS.git \
    --pr PR_NUMBER [--pr PR_NUMBER ...] [--fetch]

By default, all reads use local Git objects. --fetch reads immutable commit histories
and only the Git directory objects needed to locate these two files. Output JSON
contains individual three-dot comparisons; identical paths do not establish broad
clearance for descendants, alternative reductions, renamed IDs or any other file.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess

ROOT = "Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1."
FILES = tuple(ROOT + leaf + ".lean" for leaf in ("H3.R1.H2", "H4.R1.H3"))
PATHS = tuple("proofs/" + name for name in FILES)
NATIVE_ERRORS = (ValueError, OSError, UnicodeError, subprocess.SubprocessError)


class Directories:
    """Read each required tree's verified bytes once and retain only requested entries."""
    def __init__(self, guard, repo, fetch):
        self.guard = guard
        self.repo = repo
        self.fetch = fetch
        self.cache = {}

    def select(self, oid, names):
        key = (oid, names)
        if key in self.cache:
            return self.cache[key]
        g = self.guard
        try:
            raw = g.git(self.repo, "cat-file", "tree", g.checked_oid(oid))
        except NATIVE_ERRORS:
            if not self.fetch:
                raise
            # An explicit tree want with tree:0 retains that directory, with no need
            # for its child blobs or for unrelated directories.
            g.git(self.repo, "-c", "protocol.version=2", "-c", "remote.fang-paths.url=" + g.UPSTREAM,
                  "-c", "remote.fang-paths.promisor=true", "-c", "remote.fang-paths.partialCloneFilter=tree:0",
                  "fetch", "-q", "--no-tags", "--no-write-fetch-head", "--no-auto-maintenance",
                  "--no-prune", "--recurse-submodules=no", "--filter=tree:0", "--refmap=", "fang-paths", oid,
                  timeout=120)
            raw = g.git(self.repo, "cat-file", "tree", oid)
        if hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != oid:
            raise ValueError("tree bytes disagree with their Git object ID")
        selected = {name:None for name in names}
        encoded = {name.encode():name for name in names}
        start = 0
        while start < len(raw):
            space = raw.index(b" ", start)
            end = raw.index(b"\0", space + 1)
            mode = raw[start:space]
            if mode not in (b"40000", b"100644", b"100755", b"120000", b"160000") or end+21 > len(raw):
                raise ValueError("malformed Git tree entry")
            filename = raw[space+1:end]
            if filename in encoded:
                name = encoded[filename]
                if selected[name] is not None:
                    raise ValueError("duplicate requested name in a Git tree")
                selected[name] = {"mode":mode.decode(), "oid":raw[end+1:end+21].hex()}
            start = end + 21
        self.cache[key] = selected
        return selected


def compare(guard, audit, repo, dirs, row):
    n, base, head = row
    result = {"pr":n, "base":base, "head":head, "paths":{}}
    try:
        mb, ahead = audit.full_merge_pair(repo, base, head)
        left = guard.commit_tree(repo, mb)
        right = guard.commit_tree(repo, head)
        result.update(merge_base=mb, ahead=ahead, merge_base_tree=left, head_tree=right)
        if left == right:
            result["paths"] = {path:{"state":"unchanged", "reason":"identical root tree"} for path in PATHS}
            return result
        ld, rd = (dirs.select(oid, ("proofs",))["proofs"] for oid in (left,right))
        result.update(merge_base_proofs_entry=ld, head_proofs_entry=rd)
        if ld == rd:
            result["paths"] = {path:{"state":"unchanged", "reason":"identical proofs directory entry"}
                               for path in PATHS}
            return result
        def visible(entry):
            if entry is None or entry["mode"] != "40000":
                return {name:None for name in FILES}
            return dirs.select(entry["oid"], FILES)
        before, after = visible(ld), visible(rd)
        for path, name in zip(PATHS, FILES):
            a, b = before[name], after[name]
            if a == b:
                state = "unchanged"
            elif a is None:
                state = "added"
            elif b is None:
                state = "removed"
            else:
                state = "modified"
            result["paths"][path] = {"state":state, "before":a, "after":b}
    except NATIVE_ERRORS as error:
        result["paths"] = {path:{"state":"unresolved", "reason":str(error)[:240]} for path in PATHS}
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("guard", type=Path)
    parser.add_argument("auditor_checkout", type=Path)
    parser.add_argument("inventory", type=Path)
    parser.add_argument("repo", type=Path)
    parser.add_argument("--pr", type=int, action="append", required=True)
    parser.add_argument("--fetch", action="store_true")
    args = parser.parse_args()
    os.environ.update(GIT_NO_REPLACE_OBJECTS="1", GIT_GRAFT_FILE=os.devnull, GIT_NO_LAZY_FETCH="1")
    spec = importlib.util.spec_from_file_location("empty_guard", args.guard)
    g = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(g)
    audit = g.load_auditor(args.auditor_checkout)
    summary_path = args.inventory / "summary.json"
    gaps = args.inventory / "unresolved.jsonl.gz"
    summary = json.loads(summary_path.read_text())
    if g.digest(gaps) != summary["sha256"][gaps.name]:
        raise ValueError("unresolved input digest mismatch")
    wanted = set(args.pr)
    if len(wanted) != len(args.pr) or any(n <= 0 for n in wanted):
        raise ValueError("supply distinct positive PR numbers")
    rows = {}
    for raw in g.rows(gaps):
        n, base, head = g.row_version(raw)
        if n in wanted:
            if n in rows:
                raise ValueError("ambiguous unresolved identity")
            rows[n] = (n,base,head)
    if rows.keys() != wanted:
        raise ValueError("at least one requested version is absent from unresolved input")
    if args.fetch:
        values = list(rows.values())
        for k in range(0,len(values),24):
            try:
                g.hydrate(args.repo,values[k:k+24],210)
            except NATIVE_ERRORS:
                pass
    directories = Directories(g,args.repo,args.fetch)
    records = [compare(g,audit,args.repo,directories,rows[n]) for n in sorted(rows)]
    print(json.dumps({"source_summary_sha256":g.digest(summary_path), "source_unresolved_sha256":g.digest(gaps),
                      "scope":list(PATHS), "auditor_revision":g.AUDITOR, "versions":records},
                     indent=2,sort_keys=True))


if __name__ == "__main__":
    main()
