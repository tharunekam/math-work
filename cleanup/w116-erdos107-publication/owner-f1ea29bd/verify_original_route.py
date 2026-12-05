"""Verify the original W116 source and publication-input binding in a local Git object store.

Usage: python3 -IB verify_original_route.py /path/to/open-math-agents original-route-guard.json
Reads Git objects only. This does not refresh live signed/PR indices or submit anything.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


def main(repository, record_file):
    record = json.loads(Path(record_file).read_text())
    base, head, canonical = (record[key] for key in ("base", "head", "canonical"))
    env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
           "GIT_GRAFT_FILE": os.devnull, "GIT_ALLOW_PROTOCOL": "", "GIT_TERMINAL_PROMPT": "0"}

    def git(*args):
        return subprocess.run(["git", "-C", repository, *args], check=True, capture_output=True,
                              timeout=60, env=env).stdout

    def tree(revision, paths):
        out = {}
        for entry in git("ls-tree", "-r", "-z", "--full-tree", revision, "--", *sorted(paths)).split(b"\0"):
            if not entry:
                continue
            metadata, path = entry.split(b"\t", 1)
            mode, kind, oid = metadata.decode("ascii").split()
            name = path.decode("utf-8")
            if name not in paths or name in out or kind != "blob" or mode != "100644":
                raise ValueError("unexpected tree entry " + name)
            out[name] = oid
        return out

    parent = git("cat-file", "commit", head).split(b"\n\n", 1)[0]
    parents = [line[7:].decode("ascii") for line in parent.splitlines() if line.startswith(b"parent ")]
    assert parents == [base], "original head parent differs"
    expected = {path: row["blob"] for path, row in record["files"].items()}
    assert not tree(base, expected), "candidate was already present at its base"
    assert tree(head, expected) == expected, "original fork source hashes differ"
    diff = git("diff-tree", "-r", "--no-renames", "--no-ext-diff", "--no-commit-id",
               "--name-status", "-z", base, head, "--").split(b"\0")
    assert diff[-1] == b"" and len(diff) % 2 == 1, "malformed native diff"
    assert sorted(zip(diff[:-1:2], diff[1:-1:2])) == sorted(
        (b"A", path.encode()) for path in expected), "original branch changes differ"
    for path, item in record["files"].items():
        source = git("cat-file", "blob", item["blob"])
        assert len(source) == item["bytes"], path
        assert hashlib.sha256(source).hexdigest() == item["sha256"], path
    assert not tree(canonical, record["exclusion_paths"]), "canonical occupancy changed"
    unchanged = {**record["tools"], **record["prerequisites"]}
    absent = record["absent_input_paths"]
    assert tree(base, unchanged.keys() | set(absent)) == unchanged, "original inputs differ"
    assert tree(canonical, unchanged.keys() | set(absent)) == unchanged, "current inputs differ"
    checked = set()
    for path in expected:
        pieces = Path(path).stem.split(".")
        checked.update(".".join(pieces[:end]) for end in range(1, len(pieces) + 1))

    def catalog(revision):
        raw = git("show", revision + ":data/catalog.json")
        data = json.loads(raw)
        for row in data["problems"]:
            status = row.get("erdosState")
            if row["id"] not in checked and status in {
                    "open (Lean)", "proved (Lean)", "disproved (Lean)", "solved (Lean)"}:
                row["erdosState"] = status.removesuffix(" (Lean)")
        return data

    assert catalog(base) == catalog(canonical), "publisher catalog normalization differs"
    print(json.dumps({"result": "passed", "head": head, "base": base, "canonical": canonical,
                      "source_files": len(expected), "live_priority_refreshed": False,
                      "submission_performed": False}, sort_keys=True))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    main(sys.argv[1], sys.argv[2])
