"""Validate a pinned result's streams and log the exact watched paths and coverage."""
import gzip
import hashlib
import importlib.util
import json
from collections import Counter
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("batch_paths", HERE / "audit.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def checked_rows(folder, summary, name):
    path = folder / name
    with path.open("rb") as stream:
        assert hashlib.file_digest(stream, "sha256").hexdigest() == summary["checksums"][name]
    with gzip.open(path, "rt") as stream:
        yield from (json.loads(line) for line in stream)


def report(folder):
    summary = json.loads((folder / "summary.json").read_text())
    assert summary["schema"] == audit.SCHEMA and summary["repository"] == audit.oma.UPSTREAM
    watch = audit.watch_function(json.loads((HERE / "watch.json").read_text()))
    current = {}
    n = 0
    for row in checked_rows(folder, summary, "pr-paths.jsonl.gz"):
        number = row["pr"]
        assert number not in current
        current[number] = (row["base"], row["head"])
        n += 1
        for path in row["paths"]:
            if watch(path):
                print("W68-ACTUAL-HIT " + audit.packed({"roster": summary["run"], "pr": number,
                      "head": row["head"], "base": row["base"], "author": row["author"],
                      "path": path, "keys": watch(path)}), flush=True)
    assert n == summary["verified"]
    gaps = Counter(row["reason"] for row in checked_rows(folder, summary, "unresolved.jsonl.gz"))
    assert sum(gaps.values()) == summary["unresolved"]
    print("W68-ACTUAL-COVERAGE " + audit.packed({"run": summary["run"], "phase":summary["reported_inventory"],
          "status":summary["status"], "listed": summary["listed"], "verified": n,
          "unresolved":summary["unresolved"], "reasons":gaps.most_common(6)}), flush=True)


if __name__ == "__main__":
    report(Path(sys.argv[1]))
