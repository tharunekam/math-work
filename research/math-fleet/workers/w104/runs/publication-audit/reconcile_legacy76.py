"""Replay the Dec 3 signed 76-file packet against its original fork and canonical main."""
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path
from urllib.request import Request, urlopen
import hashlib
import json
import subprocess
import sys
import time

from verify_new_signature import verify

SID = "7719e93de7a058b756cf5aac"
SOURCE = "3068e3a67b9dc1d8f3383aa8c026fce1603d7a2f"
OWNER_REPO = "tharunekam/open-math-agents"
CANONICAL_REPO = "lefttosolve2/open-math-agents"
LEGACY_PR = 193849

def fetch(url):
    for attempt in range(4):
        try:
            with urlopen(Request(url, headers={"User-Agent": "Open-Math-Research"}), timeout=35) as response:
                return response.read()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)

def git_blob(data):
    prefix = f"blob {len(data)}\0".encode()
    return hashlib.sha1(prefix + data).hexdigest()

def bind(item, source_repo, source_tree):
    assert source_tree[item["path"]] == item["gitBlob"]
    data = subprocess.check_output(["git", "-C", str(source_repo), "cat-file", "blob", item["gitBlob"]])
    blob = git_blob(data)
    sha = hashlib.sha256(data).hexdigest()
    assert (blob, sha) == (item["gitBlob"], item["sha256"]), item["path"]
    return {"seq": item["seq"], "path": item["path"], "blob": blob, "sha256": sha,
            "bytes": len(data), "worker": "original signed packet; see proof source for attribution"}

def git(*args):
    return subprocess.check_output(["git", *map(str, args)], text=True).strip()

def main(retries_file, out):
    out.mkdir(parents=True, exist_ok=True)
    receipt = json.loads(fetch("https://lefttosolve.com/api/submissions/" + SID))
    assert receipt["id"] == SID and receipt["handle"] == "tharunekam"
    source_repo = out / "source.git"
    if not source_repo.exists():
        git("init", "--bare", source_repo)
        git("-C", source_repo, "remote", "add", "origin", "https://github.com/" + OWNER_REPO + ".git")
    git("-C", source_repo, "fetch", "--quiet", "--depth=1", "--filter=blob:none",
        "--no-tags", "origin", SOURCE)
    expected = {r["path"]: r["gitBlob"] for r in receipt["receipts"]}
    listing = git("-C", source_repo, "ls-tree", SOURCE, "--", *sorted(expected))
    source_tree = {l.split("\t")[1]: l.split()[2] for l in listing.splitlines()}
    assert source_tree == expected
    git("-C", source_repo, "fetch", "--quiet", "--depth=1", "--no-tags", "origin",
        *sorted(set(expected.values())))
    sources = [bind(item, source_repo, source_tree) for item in receipt["receipts"]]
    assert len(sources) == len({r["path"] for r in sources}) == 76
    source_file = out / "original-source.json"
    source_file.write_text(json.dumps({"head": SOURCE, "rows": sources}, indent=2) + "\n")
    verify(SID, source_file, out)
    retry = json.loads(retries_file.read_text())
    assert retry["submission"] == SID and retry["source_batch"]["head"] == SOURCE
    verified = {r["path"]: r for r in sources}
    signed = {r["seq"]: r for r in receipt["receipts"]}
    assert len(retry["files"]) == 73
    for row in retry["files"]:
        assert (row["sha256"], row["git_blob"]) == (verified[row["path"]]["sha256"], verified[row["path"]]["blob"])
    paths = {r["path"] for r in sources} | {r["prerequisite"]["path"] for r in retry["files"]}
    mirror = out / "canonical.git"
    if not mirror.exists():
        git("init", "--bare", mirror)
        git("-C", mirror, "remote", "add", "origin", "https://github.com/" + CANONICAL_REPO + ".git")
    git("-C", mirror, "fetch", "--quiet", "--depth=1", "--filter=blob:none", "--no-tags", "origin", "refs/heads/main")
    head = git("-C", mirror, "rev-parse", "FETCH_HEAD")
    tree = git("-C", mirror, "ls-tree", head, "--", *sorted(paths))
    observed = {l.split("\t")[1]: l.split()[2] for l in tree.splitlines()}
    pr = json.loads(fetch(f"https://api.github.com/repos/{CANONICAL_REPO}/pulls/{LEGACY_PR}"))
    additions = json.loads(fetch(f"https://api.github.com/repos/{CANONICAL_REPO}/pulls/{LEGACY_PR}/files?per_page=100"))
    pr_blobs = {a["filename"]: a["sha"] for a in additions if a["status"] == "added"}
    checks = []
    for row in retry["files"]:
        pre = row["prerequisite"]
        checks.append({"seq": row["seq"], "path": row["path"], "original_state": signed[row["seq"]]["state"],
                       "historical_reason": row["reason"], "source_blob": row["git_blob"],
                       "canonical_blob": observed.get(row["path"]), "prerequisite": pre["path"],
                       "required_prerequisite_blob": pre["git_blob"], "canonical_prerequisite": observed.get(pre["path"]),
                       "immediate_prerequisite_matches": pre["git_blob"] == observed.get(pre["path"]),
                       "same_blob_in_pr": pr_blobs.get(row["path"]) == row["git_blob"]})
    states = [{k: r.get(k) for k in ["seq", "state", "path", "sha256", "gitBlob", "landed", "commit", "pr"]} |
              {"canonical_blob": observed.get(r["path"])} for r in signed.values()]
    output = {"checked_at": datetime.now(timezone.utc).isoformat(), "canonical": head, "source_commit": SOURCE,
              "signed_submission": SID, "state_counts": dict(Counter(r["state"] for r in states)),
              "original_source_bytes": sum(r["bytes"] for r in sources),
              "signed_rows": states, "dependency_cases": checks, "upstream_pr": LEGACY_PR,
              "pr_author": pr["user"]["login"], "pr_state": pr["state"], "pr_head": pr["head"]["sha"],
              "pr_merge": pr["merge_commit_sha"] if pr["merged_at"] else None}
    (out / "reconciliation.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"canonical": head, "states": output["state_counts"], "sources": len(sources),
                      "ready": [r["seq"] for r in checks if r["immediate_prerequisite_matches"]],
                      "already_covered": [r["seq"] for r in checks if r["same_blob_in_pr"]]}), flush=True)

if __name__ == "__main__":
    main(Path(sys.argv[1]), Path(sys.argv[2]))
