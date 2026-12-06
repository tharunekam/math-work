"""Retire repeated stock jobs only if their original counterpart still provides the same source check."""

import json
import os
import subprocess

REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/w402"
REPEATED_HEAD = "6dcbb8edb60088b069b740fd6bab934bb75b9fee"
ORIGINAL_HEAD = "367098ee5885846f64a1695857b1db80f1852776"
PAIRS = [(47686562915, 47667637309), (47686562939, 47667637207),
         (47686562900, 47667637308), (47686562959, 47667637192)]


def read(run, suffix=""):
    endpoint = f"repos/{REPOSITORY}/actions/runs/{run}{suffix}"
    response = subprocess.check_output(["gh", "api", endpoint], timeout=30)
    return json.loads(response)


def observe(repeated, original):
    candidate, retained = read(repeated), read(original)
    if candidate["head_branch"] != BRANCH or retained["head_branch"] != BRANCH:
        return "worker changed"
    if candidate["head_sha"] != REPEATED_HEAD or retained["head_sha"] != ORIGINAL_HEAD:
        return "source changed"
    if candidate["path"] != retained["path"] or candidate["workflow_id"] != retained["workflow_id"]:
        return "different checks"
    if retained["status"] == "completed" and retained["conclusion"] in ("skipped", "cancelled", "stale"):
        return "original unavailable"
    if candidate["status"] not in ("queued", "pending", "waiting"):
        return "already running or complete"
    jobs = read(repeated, "/jobs?per_page=100")
    if jobs["total_count"] != len(jobs["jobs"]) or any(
        job["status"] not in ("queued", "pending", "waiting") for job in jobs["jobs"]
    ):
        return "original compilation has started"
    if read(repeated)["status"] not in ("queued", "pending", "waiting"):
        return "already running or complete"
    endpoint = f"repos/{REPOSITORY}/actions/runs/{repeated}/cancel"
    subprocess.run(["gh", "api", "--method", "POST", endpoint], check=True, timeout=30)
    return f"retired repeated run with original {original} retained"


if __name__ == "__main__":
    if os.environ.get("GITHUB_REPOSITORY") != REPOSITORY or os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise SystemExit("different repository or branch")
    for repeated_id, original_id in PAIRS:
        print(repeated_id, observe(repeated_id, original_id), flush=True)
