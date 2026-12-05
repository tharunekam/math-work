"""Record the exact W406 proof bytes from an immutable commit on the real upstream main branch."""
import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

from prepare_publication import PARENT, PARENT_BLOB, PROBLEM, TARGET, UPSTREAM

def api(path, query=None, allow_missing=False):
    url = "https://api.github.com/repos/" + UPSTREAM + "/" + path
    if query:
        url += "?" + urlencode(query)
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "W406-upstream-landing-receipt"}
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    try:
        with urlopen(Request(url, headers=headers), timeout=45) as response:
            return json.load(response)
    except HTTPError as err:
        if allow_missing and err.code == 404:
            return None
        raise

def write_bytes_once(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError("a different immutable file already occupies " + str(path))
    else:
        path.write_bytes(data)

def record(packet, out):
    if packet["problem"] != PROBLEM or packet["path"] != TARGET or packet["upstream"] != UPSTREAM:
        raise ValueError("wrong registered W406 publication packet")
    head = api("git/ref/heads/main")["object"]["sha"]
    source = api("contents/" + TARGET, {"ref": head}, allow_missing=True)
    if source is None:
        print(json.dumps({"repository": UPSTREAM, "main": head, "path": TARGET, "status": "PENDING"}))
        return 2
    if source["encoding"] != "base64":
        raise ValueError("GitHub did not return the canonical proof content")
    data = base64.b64decode(source["content"])
    blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    digest = hashlib.sha256(data).hexdigest()
    if (blob, digest, len(data)) != (source["sha"], packet["proof_sha256"], packet["proof_bytes"]) or blob != packet["proof_git_blob"]:
        print(json.dumps({"repository": UPSTREAM, "main": head, "path": TARGET, "status": "DIFFERENT_CANONICAL_PROOF",
                          "actual_blob": blob, "expected_blob": packet["proof_git_blob"], "actual_sha256": digest}))
        return 3
    parent = api("contents/" + PARENT, {"ref": head})["sha"]
    known = api("pulls", {"state": "all", "base": "main", "head": "tharunekam:" + packet["head_branch"], "per_page": 100})
    related = []
    for item in known:
        entry = {"number": item["number"], "url": item["html_url"], "merged_at": item["merged_at"],
                 "merge_commit": item["merge_commit_sha"], "head": item["head"]["sha"]}
        if item["merged_at"] and item["merge_commit_sha"]:
            merge = item["merge_commit_sha"]
            obj = api("contents/" + TARGET, {"ref": merge}, allow_missing=True)
            comparison = api("compare/" + merge + "..." + head, {"per_page": 1})
            entry.update({"merge_blob": obj and obj["sha"], "main_descends_from_merge":
                          comparison["status"] in ("ahead", "identical") and comparison["merge_base_commit"]["sha"] == merge})
        related.append(entry)
    hist = api("commits", {"sha": head, "path": TARGET, "per_page": 1})
    path_commit = hist[0] if hist else None
    if path_commit is None:
        raise ValueError("the canonical proof appeared without path history")
    origin = path_commit["sha"]
    before = []
    for old in path_commit["parents"]:
        obj = api("contents/" + TARGET, {"ref": old["sha"]}, allow_missing=True)
        before.append({"revision": old["sha"], "proof_blob": obj and obj["sha"]})
    landing = {"status": "CANONICAL_PROOF_MATCHES", "repository": UPSTREAM, "ref": "refs/heads/main", "main": head,
               "verified_utc": datetime.now(timezone.utc).isoformat(), "path": TARGET,
               "upstream_permalink": f"https://github.com/{UPSTREAM}/blob/{head}/{TARGET}",
               "proof_bytes": len(data), "proof_git_blob": blob, "proof_sha256": digest,
               "prerequisite": PARENT, "prerequisite_at_current_main": parent, "prerequisite_at_stock_run": PARENT_BLOB,
               "stock_run": packet["stock_run"], "committed_stock_receipt": packet["committed_stock_receipt"],
               "latest_path_commit": origin, "prior_parent_objects": before, "matching_submission_head_public_prs": related}
    dest = out / head
    write_bytes_once(dest / TARGET, data)
    # Rechecking the same main commit preserves the original timestamp and original observations.
    result = dest / "upstream-landing.json"
    if result.exists():
        old = json.loads(result.read_text())
        if any(old[k] != landing[k] for k in ("repository", "main", "path", "proof_git_blob", "proof_sha256")):
            raise ValueError("existing canonical receipt identity mismatch")
    else:
        write_bytes_once(result, (json.dumps(landing, indent=2, sort_keys=True) + "\n").encode())
    print(json.dumps(landing, indent=2))
    return 0

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("publication", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    raise SystemExit(record(json.loads(args.publication.read_text()), args.output))
