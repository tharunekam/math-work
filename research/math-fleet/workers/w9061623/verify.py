"""Reconcile the signed five-file submission against the canonical Git objects."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
repository = Path(sys.argv[1]).resolve()
head = sys.argv[2]
signed = json.loads((root / "44532-decision.json").read_text())
assert signed["handle"] == "tharunekam" and signed["accepted"] == 5

def git(*args):
    return subprocess.check_output(["git", "-C", str(repository), *args])

records = []
for row in signed["receipts"]:
    path = row["path"]
    state = row["state"]
    entry = {k: row[k] for k in ("seq", "path", "state", "gitBlob", "sha256")}
    if state == "landed":
        landing = row["landed"]
        for revision in [landing, head]:
            obj = revision + ":" + path
            assert git("rev-parse", obj).decode().strip() == row["gitBlob"]
            assert hashlib.sha256(git("cat-file", "blob", obj)).hexdigest() == row["sha256"]
        log = git("show", "-s", "--format=%B", landing).decode()
        assert f"Receipt: {row['seq']} {path} tharunekam " in log
        entry.update(landing_commit=landing, landing_date=git("show","-s","--format=%cI",landing).decode().strip(),verified_current=True)
    elif state == "queued":
        assert git("ls-tree", head, "--", path) == b""
    else:
        raise ValueError(state)
    records.append(entry)
result = dict(handle="tharunekam", verified_main=head, envelope=signed["id"], canonical_repository="lefttosolve2/open-math-agents", entries=records)
(root / "RESULT.json").write_text(json.dumps(result, indent=2) + "\n")
