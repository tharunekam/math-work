#!/usr/bin/env python3
"""Inspect the exact published W390 head before a PR create or after a 502/timeout.

Usage: python3 -I inspect_w390_pr.py <verified submission commit>
Exit 0 identifies an existing exact open/merged PR; 3 means no matching
GitHub PR was observed; 4 means reconcile a closed/reused/unexpected head.
API errors exit nonzero and cannot authorize a creation retry.
"""
import argparse
import json
import re
import subprocess
import sys
from urllib.parse import quote

UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"
BRANCH = "batch/w390-erdos500-induced-removal"
BASE = "main"
ITEM = "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.lean"


def api(path, fields=(), *, pages=False):
    cmd = ["gh", "api", "-X", "GET"]
    if pages:
        cmd += ["--paginate", "--slurp"]
    cmd.append(path)
    for key, value in fields:
        cmd += ["-f", key + "=" + value]
    data = json.loads(subprocess.check_output(cmd, timeout=120))
    if pages:
        if not isinstance(data, list) or not all(isinstance(page, list) for page in data):
            raise ValueError("Expected paginated GitHub lists")
        return [row for page in data for row in page]
    return data


def inspect(head):
    # A transient read failure must never turn into an empty list and trigger
    # a second create. The fork ref exists even before GitHub creates a PR.
    tip = api(f"repos/{FORK}/git/ref/heads/" + quote(BRANCH, safe="/"))["object"]
    if tip["type"] != "commit" or tip["sha"] != head:
        return 4, {"disposition": "fork_head_mismatch", "expected": head, "tip": tip}

    listed = api(f"repos/{UPSTREAM}/pulls",
                 [("state", "all"), ("head", "tharunekam:" + BRANCH), ("per_page", "100")],
                 pages=True)
    # This authoritative list includes closed PRs and PRs redirected to a
    # different base. Querying upstream's commit endpoint can give 404 before
    # the first PR, because the submission commit currently lives in the fork.
    rows = []
    for number in sorted({pr["number"] for pr in listed}):
        pr = api(f"repos/{UPSTREAM}/pulls/{number}")
        paths = api(f"repos/{UPSTREAM}/pulls/{number}/files",
                    [("per_page", "100")], pages=True)
        src, dest = pr["head"], pr["base"]
        exact = ((src.get("repo") or {}).get("full_name") == FORK
                 and src["ref"] == BRANCH and src["sha"] == head
                 and dest["repo"]["full_name"] == UPSTREAM and dest["ref"] == BASE
                 and [(item["status"], item["filename"]) for item in paths] == [("added", ITEM)])
        rows.append({"number": number, "url": pr["html_url"], "state": pr["state"],
                     "merged_at": pr["merged_at"], "head": src["sha"],
                     "exact": exact})
    if not rows:
        return 3, {"disposition": "no_github_pr_observed", "head": head, "rows": []}
    if len(rows) == 1 and rows[0]["exact"] and (rows[0]["merged_at"] or rows[0]["state"] == "open"):
        return 0, {"disposition": "use_existing_pr", "rows": rows}
    return 4, {"disposition": "reconcile_existing_history", "rows": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("head")
    head = parser.parse_args().head
    if not re.fullmatch(r"[0-9a-f]{40}", head):
        parser.error("expected a full verified Git commit SHA-1")
    status, result = inspect(head)
    print(json.dumps(result, indent=2))
    sys.exit(status)
