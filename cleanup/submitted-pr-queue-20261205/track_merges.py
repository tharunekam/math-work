"""Record canonical merges for the exact proof heads in the w60 submission audit."""

import json
import os
import subprocess
import time
from datetime import datetime, timezone
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import Request, urlopen

WORK = "tharunekam/math-work"
UPSTREAM = "lefttosolve2/open-math-agents"
BRANCH = "research/math-fleet/w60"
LEDGER = "cleanup/submitted-pr-queue-20261205/STATE.json"


def api(endpoint):
    req = Request("https://api.github.com/repos/" + UPSTREAM + "/" + endpoint, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "User-Agent": "math-work-w60-publication-audit",
    })
    with urlopen(req, timeout=20) as response:
        return json.load(response)


def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()


def proof_merge(row, base):
    pr = api("pulls/" + str(row["pull_number"]))
    if not pr["merged"]:
        if pr["state"] == "closed":
            print("Closed without a merge; inspect PR", pr["number"], flush=True)
        return None
    if (pr["base"]["repo"]["full_name"] != UPSTREAM or pr["base"]["ref"] != "main"
            or pr["user"]["login"] != "tharunekam" or pr["head"]["sha"] != row["head_sha"]):
        print("Changed head, credit, or base; inspect PR", pr["number"], flush=True)
        return None
    path = row["path"]
    if not path.startswith("proofs/") or ".." in path or not path.endswith(".lean"):
        raise ValueError("Unexpected proof path")
    prefix = "contents/" + quote(path) + "?ref="
    if not pr.get("merge_commit_sha") or not pr.get("merged_at"):
        return None
    file = api(prefix + base)
    merged_file = api(prefix + pr["merge_commit_sha"])
    if file["sha"] != row["proof_blob"] or merged_file["sha"] != row["proof_blob"]:
        print("Canonical blob differs; inspect PR", pr["number"], flush=True)
        return None
    return dict(status="MERGED", merged_at=pr["merged_at"], merge_commit=pr["merge_commit_sha"],
                merge_url=pr["html_url"], merged_by=pr["merged_by"]["login"],
                author=pr["user"]["login"], canonical_blob=file["sha"], verified_on=base)


def refresh():
    git("fetch", "--no-tags", "--depth=1", "origin", "refs/heads/" + BRANCH)
    head = git("rev-parse", "FETCH_HEAD")
    git("checkout", "--quiet", "--detach", head)
    with open(LEDGER) as f:
        ledger = json.load(f)
    pending = [r for r in ledger["pulls"] if r["status"] == "SUBMITTED"]
    if not pending:
        return True
    base = api("git/ref/heads/main")["object"]["sha"]
    confirmed = []
    for row in pending:
        try:
            merge = proof_merge(row, base)
        except (HTTPError, URLError, TimeoutError) as e:
            print("Lookup deferred for PR", row["pull_number"], type(e).__name__, flush=True)
            continue
        if merge:
            row.update(merge)
            confirmed.append(row["pull_number"])
    if not confirmed:
        return False
    ledger["status_counts"] = {s: sum(row["status"] == s for row in ledger["pulls"])
                               for s in ("MERGED", "SUBMITTED")}
    ledger["last_incremental_check"] = {
        "at": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "main": base, "verified_prs": confirmed,
    }
    with open(LEDGER, "w") as f:
        json.dump(ledger, f, indent=2, ensure_ascii=False)
        f.write("\n")
    git("add", "--", LEDGER)
    git("commit", "-m", "Confirm upstream proof merges " + ", ".join("#" + str(n) for n in confirmed))
    # The commit is based on the observed head. A concurrent fast-forward rejects this
    # non-forced push. The next cycle reads the new ledger and rebuilds the change.
    git("push", "origin", "HEAD:refs/heads/" + BRANCH)
    print("Recorded canonical merges", confirmed, flush=True)
    return ledger["status_counts"]["SUBMITTED"] == 0


if __name__ == "__main__":
    if os.environ.get("GITHUB_REPOSITORY") != WORK or os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise SystemExit("This tracker is restricted to the w60 research branch")
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    print('Tracking the accepted proof heads recorded in ' + LEDGER, flush=True)
    deadline = time.monotonic() + 5.5 * 60 * 60
    while time.monotonic() < deadline:
        try:
            if refresh():
                print("All tracked proof heads landed.", flush=True)
                break
        except (HTTPError, URLError, TimeoutError, subprocess.CalledProcessError) as e:
            print("Transient synchronization failure:", type(e).__name__, flush=True)
        time.sleep(240)
    else:
        print("Runner window ended. Outstanding proofs retain their submitted state.", flush=True)
