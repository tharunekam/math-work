"""Coordinate only the two original queued rank searches replaced by this Windows replay."""
import argparse
import json
import os
from pathlib import Path
import urllib.request

SEARCHES = {
    "general": (47593887679, "d3e03364ab225e898a9fa33cb0859523372d8de1",
                ".github/workflows/w122-chebyshev-rank.yml",
                {145906293196, 145906293433, 145906293485}),
    "five": (47594942805, "7dbcf4071f1bdad2821f404f2de4bf3807a8d3e9",
             ".github/workflows/w122-known-five-basis.yml", {145909622690}),
}

def coordinate(lane):
    run_id, source, path, job_ids = SEARCHES[lane]
    url = f"https://api.github.com/repos/tharunekam/math-work/actions/runs/{run_id}"
    headers = {"Authorization": "Bearer " + os.environ["GH_TOKEN"],
               "Accept": "application/vnd.github+json"}
    def fetch(suffix=""):
        request = urllib.request.Request(url + suffix, headers=headers)
        with urllib.request.urlopen(request, timeout=30) as response:
            return json.load(response)
    def inspect():
        run = fetch()
        jobs = fetch("/jobs?per_page=10")
        if not (run["id"] == run_id and run["run_attempt"] == 1 and run["head_sha"] == source
                and run["repository"]["full_name"] == "tharunekam/math-work"
                and run["head_branch"] == "research/math-fleet/w122" and run["path"] == path
                and {job["id"] for job in jobs["jobs"]} == job_ids
                and jobs["total_count"] == len(job_ids)):
            raise ValueError("Unexpected predecessor identity")
        if run["status"] == "queued" and all(job["status"] == "queued" and not job.get("runner_name")
                                             for job in jobs["jobs"]):
            return "waiting"
        if run["status"] == "completed" and run["conclusion"] in ("cancelled", "failure", "timed_out"):
            return "retry"
        return "preserve"
    state = inspect()
    if state == "waiting":
        state = inspect()
        if state == "waiting":
            request = urllib.request.Request(url + "/cancel", data=b"", headers=headers, method="POST")
            with urllib.request.urlopen(request, timeout=30) as response:
                if response.status != 202:
                    raise ValueError("Cancellation was not accepted")
            state = "replaced"
    print(json.dumps({"lane": lane, "predecessor": run_id, "state": state, "source": source}))
    return state in ("replaced","retry")

if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    args=parser.parse_args()
    with args.output.open("a", encoding="utf-8") as out:
        for lane in SEARCHES:
            print(f"{lane}={str(coordinate(lane)).lower()}", file=out,flush=True)
