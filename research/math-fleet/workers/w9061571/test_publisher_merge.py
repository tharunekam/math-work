"""Validate the actual intake PR merge tree and preservation of existing ready rows."""

import argparse
import importlib.util
import json
from pathlib import Path
import re
import subprocess


WORKER = Path(__file__).resolve().parent
BASE = WORKER / "intake-base"
REPOSITORY = BASE / "repo.git"


def git(*arguments):
    return subprocess.check_output(["git", "-C", str(REPOSITORY), *arguments], timeout=180)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pr", type=int)
    parser.add_argument("head")
    args = parser.parse_args()
    assert args.pr > 0 and re.fullmatch(r"[0-9a-f]{40}", args.head)
    preview = "refs/w9061571-audit/preview"
    git("fetch", "--quiet", "--no-tags", "--no-auto-gc", "--filter=tree:0", "--depth=2",
        "origin", "refs/pull/" + str(args.pr) + "/merge:" + preview)
    merge = git("rev-parse", preview).decode().strip()
    base, head = git("show", "-s", "--format=%P", merge).decode().split()
    assert head == args.head
    path = "verification/oma-publication/ready.json"
    previous = json.loads(git("show", base + ":" + path))
    current = json.loads(git("show", merge + ":" + path))
    row = json.loads((WORKER / "intake/row.json").read_bytes())
    assert sum(item["path"] == row["path"] for item in current["files"]) == 1
    assert row in current["files"]
    assert [item for item in current["files"] if item["path"] != row["path"]] == previous["files"]
    assert {key: value for key, value in current.items() if key != "files"} == {
        key: value for key, value in previous.items() if key != "files"
    }
    assert git("show", base + ":tools/oma_publish.py") == (BASE / "oma_publish.py").read_bytes()
    spec = importlib.util.spec_from_file_location("a262_merge_publisher", BASE / "oma_publish.py")
    publisher = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(publisher)
    candidate = publisher.archive_candidate(
        str(REPOSITORY), merge, "verification/oma-publication", row["path"],
        row["source"], row["sha256"], row["receipt"], row["receipt_sha256"],
    )
    assert candidate["prerequisite_path"] == row["prerequisite_path"]
    result = {
        "pr": args.pr, "base": base, "head": head, "github_test_merge": merge,
        "old_rows": len(previous["files"]), "new_rows": len(current["files"]),
        "source_sha256": candidate["digest"], "real_archive_candidate": "passed",
        "other_rows_preserved": True,
    }
    (WORKER / "intake/github-test-merge.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
