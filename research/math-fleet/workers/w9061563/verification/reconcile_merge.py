"""Record H1 only after the canonical proof and its PR ancestry both match."""
import base64
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

upstream = "lefttosolve2/open-math-agents"
worker = "research/math-fleet/workers/w9061563"
branch = "research/math-fleet/w9061563"
target = "proofs/Erdos13.erdos_13.variants.general.R2.H4.R1.H1.lean"
head = "6697433655b00e19ac62dab515badeaa2d43c37c"
digest = "686bf044c545b4c559d332542bf38b834c887bcad71a709ec3361a1d0c8a418f"
blob = "16eb9dd84839502d9d9544ad5945d8023bd00ba7"
pr_number = 218838

def api(path, missing_ok=False):
    request = urllib.request.Request(
        "https://api.github.com/repos/" + upstream + "/" + path,
        headers={"Accept": "application/vnd.github+json", "User-Agent": "Erdos13-merge-reconciliation",
                 "Authorization": "Bearer " + os.environ["GH_TOKEN"]})
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)
    except urllib.error.HTTPError as error:
        if missing_ok and error.code == 404:
            return None
        raise

def observed_merge():
    pull = api(f"pulls/{pr_number}")
    if pull["head"]["sha"] != head:
        raise RuntimeError("Published PR head changed; a fresh native verification is required.")
    canonical = api("git/ref/heads/main")["object"]["sha"]
    record = api("contents/" + target + "?ref=" + canonical, missing_ok=True)
    if record is None:
        if pull["state"] == "closed" and not pull["merged"]:
            raise RuntimeError("PR closed before the canonical proof landed; inspect upstream feedback.")
        return None
    actual = hashlib.sha256(base64.b64decode(record["content"])).hexdigest()
    if actual != digest or record["sha"] != blob:
        raise RuntimeError("Different proof on canonical main; preserve its authorship and reconcile manually.")
    if pull["merged"]:
        evidence = "GitHub records this PR as merged"
    else:
        comparison = api("compare/" + head + "..." + canonical + "?per_page=1")
        if comparison["merge_base_commit"]["sha"] != head:
            return None
        evidence = "verified PR head is an ancestor of the canonical main commit"
    return {"status": "MERGED", "pr":pull["html_url"], "published_head":head,
            "upstream_main_observed":canonical, "pull_merge_commit":pull["merge_commit_sha"],
            "merged_at":pull["merged_at"], "verified_at":time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime()),
            "evidence":evidence, "path":target, "blob":blob, "sha256":actual}

def git(*args):
    return subprocess.check_output(["git",*args], text=True).strip()

def archive(record):
    git("fetch","origin","refs/heads/" + branch)
    git("checkout","--detach","FETCH_HEAD")
    path = Path(worker)
    claim = json.loads((path/"CLAIM.json").read_text())
    if claim.get("status") == "MERGED":
        return
    if claim.get("status") != "SUBMITTED":
        raise RuntimeError("Worker disposition changed; leaving it untouched.")
    claim.update(status="MERGED", canonical_head=record["upstream_main_observed"],
                 merge_evidence=worker+"/MERGE.json", resolved_at=record["verified_at"])
    (path/"MERGE.json").write_text(json.dumps(record,indent=2)+"\n")
    (path/"CLAIM.json").write_text(json.dumps(claim,indent=2)+"\n")
    git("add","--",str(path/"CLAIM.json"),str(path/"MERGE.json"))
    git("-c","user.name=Math fleet verification","-c","user.email=noreply@localhost",
        "commit","-m","Erdos13 H1: record verified canonical merge of PR 218838, zero sorry")
    git("push","origin","HEAD:refs/heads/"+branch)

def main():
    deadline=time.monotonic()+int(os.getenv("WATCH_SECONDS","19500"))
    while True:
        try:
            record=observed_merge()
            if record is not None:
                archive(record)
                print(json.dumps(record))
                return
        except (urllib.error.URLError, TimeoutError, subprocess.CalledProcessError) as error:
            print("Temporary read or push error:", str(error), flush=True)
        if time.monotonic() >= deadline:
            print("Monitoring window ended. A merge was not confirmed in this run.")
            return
        time.sleep(min(300,max(0,deadline-time.monotonic())))
if __name__ == "__main__":
    main()
