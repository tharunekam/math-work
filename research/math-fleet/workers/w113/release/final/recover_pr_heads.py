"""Resolve upstream pull refs using their public immutable contributor-fork commits."""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

from audit_open_batch_trees import NEEDLES, contents, fetch_trees, git, tree, write

API = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/"

def metadata(number):
    request = urllib.request.Request(API + str(number), headers={"User-Agent": "Vega13-publisher"})
    with urllib.request.urlopen(request, timeout=25) as response:
        row = json.load(response)
    if row["number"] != number:
        raise ValueError("wrong upstream PR number")
    head = row["head"]
    return {"pr": number, "head": head["sha"], "repository": (head["repo"] or {}).get("full_name"),
            "ref": head["ref"], "changed_files": row["changed_files"], "state": row["state"]}

def inspect_group(repository, rows, scratch):
    if not re.fullmatch(r"[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+", repository):
        raise ValueError("invalid fork repository")
    heads = sorted({row["head"] for row in rows})
    if any(not re.fullmatch(r"[0-9a-f]{40}", head) for head in heads):
        raise ValueError("invalid Git object name")
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        repo = Path(tmp)
        git(repo, "init", "--bare", "--quiet")
        git(repo, "remote", "add", "fork", "https://github.com/" + repository + ".git")
        git(repo, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=1",
            "--filter=tree:0", "fork", *heads)
        roots = {}
        for head, kind, data in contents(repo, heads):
            if kind != b"commit" or not data.startswith(b"tree "):
                raise ValueError("fork returned a different Git object")
            roots[head] = data.splitlines()[0][5:].decode()
        fetch_trees(repo, "fork", roots.values())
        folders = {}
        for root, kind, data in contents(repo, roots.values()):
            if kind != b"tree":
                raise ValueError("invalid fork root")
            folders[root] = {p.decode(): oid for p, oid in tree(data) if p in (b"proofs", b"reductions")}
        hits = {}
        unique = {o for dirs in folders.values() for o in dirs.values()}
        fetch_trees(repo, "fork", unique)
        for oid, kind, data in contents(repo, unique):
            if kind != b"tree":
                raise ValueError("invalid source directory")
            hits[oid] = {p.decode(): h for p, h in tree(data) if any(p.startswith(n) for n in NEEDLES)}
        for row in rows:
            dirs = folders[roots[row["head"]]]
            yield {**row, "dirs": dirs,
                   "matches": {f"{d}/{p}": h for d, o in dirs.items() for p, h in hits[o].items()}}

def main(census, output, scratch, seed):
    expected = set(json.loads(census.read_bytes()))
    meta = json.loads(seed.read_bytes()) if seed else {}
    tmp = output.with_name("unadvertised-metadata.json")
    if tmp.exists():
        meta.update(json.loads(tmp.read_bytes()))
    resolved = json.loads(output.read_bytes()) if output.exists() else {}
    for n in sorted(expected):
        if str(n) in meta:
            continue
        try:
            meta[str(n)] = metadata(n)
            write(tmp, meta)
        except (OSError, ValueError) as exc:
            print("unavailable metadata", n, str(exc), flush=True)
    groups = defaultdict(list)
    for n in sorted(expected - {int(k) for k in resolved}):
        row = meta.get(str(n), {})
        if row.get("repository"):
            groups[row["repository"]].append(row)
    scratch.mkdir(exist_ok=True, parents=True)
    for fork, rows in groups.items():
        queue = [rows[j:j+12] for j in range(0, len(rows), 12)]
        while queue:
            group = queue.pop(0)
            try:
                for row in inspect_group(fork, group, scratch):
                    resolved[str(row["pr"])] = row
                write(output, resolved)
                print("recovered", len(resolved), "of", len(expected), flush=True)
            except (OSError, ValueError, subprocess.SubprocessError) as exc:
                if len(group) > 1:
                    middle = len(group) // 2
                    queue.extend([group[:middle], group[middle:]])
                else:
                    print("unavailable immutable fork object", group[0]["pr"], str(exc), flush=True)
    print("remaining", sorted(expected - {int(k) for k in resolved}), flush=True)
if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("missing_refs", "output", "scratch"):
        ap.add_argument(arg, type=Path)
    ap.add_argument("--seed", type=Path)
    a = ap.parse_args()
    main(a.missing_refs, a.output, a.scratch, a.seed)
