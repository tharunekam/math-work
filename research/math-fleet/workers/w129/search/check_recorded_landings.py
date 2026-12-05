"""Bind the current proof-blob readback to existing math-work completion records."""
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
REPO = "w125/w93"
REF = "refs/w241/intake-main"

def git(*args):
    return subprocess.check_output(["git", "-C", REPO, *args])

def all_rows(node):
    if isinstance(node, list):
        for item in node:
            yield from all_rows(item)
    if isinstance(node, dict):
        if node.get("merged_at") and isinstance(node.get("pr", node.get("number")), int):
            yield node
        for value in node.values():
            yield from all_rows(value)

def main():
    target = HERE/"recent-landing-readback.json"
    result = json.loads(target.read_bytes())
    result["existing_ledger_commit"] = git("rev-parse", REF).decode().strip()
    paths = git("ls-tree", "-r", "--name-only", REF, "verification/oma-publication").decode().splitlines()
    summaries = [f for f in paths if "/fleet-landings-" in f and f.endswith("/MERGED.json")]
    summaries.extend(["verification/oma-publication/landing-followthrough-20261204.json",
                      "verification/oma-publication/reduction-landings-20261204T1607Z.json"])
    records = {}
    for path in summaries:
        for row in all_rows(json.loads(git("show", REF+":"+path))):
            records[row.get("pr", row.get("number"))] = (path, row)
    for observed in result["observations"]:
        number = observed["pr"]
        if number in records:
            path, row = records[number]
            proof = row.get("proof", {})
            blob = proof.get("blob") or row.get("gitBlob") or row.get("proof_blob") or row.get("blob")
            published = proof.get("path") or row.get("path")
            merge = row.get("merge") or row.get("merge_commit") or row.get("landed")
            when = row["merged_at"]
        else:
            location = [f for f in observed["existing_records"] if f.endswith("/MERGED.json")]
            if len(location) != 1:
                raise ValueError(f"missing an unambiguous landing record for {number}")
            path = location[0]
            row = json.loads(git("show", REF+":"+path))
            assert row["status"] == "MERGED" and row["upstream_pr"].endswith(f"/{number}")
            proof = row["proof"]
            published, blob = proof["path"], proof["git_blob_at_submission_landing_and_later_main"]
            merge, when = row["upstream_landing_commit"], row["github_merged_at"]
        assert published == observed["path"] and re.fullmatch("[0-9a-f]{40}",merge)
        assert not blob or blob == observed["canonical_blob"]
        observed.update(merged_at=when, recorded_merge=merge, existing_records=[path])
    result["newly_credited_here"] = 0
    target.write_text(json.dumps(result, indent=2)+"\n")
    print("Verified",len(result["observations"]),"previously recorded canonical landings")

if __name__ == "__main__":
    main()
