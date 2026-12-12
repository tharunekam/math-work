#!/usr/bin/env python3
"""Record exact same-run artifact IDs and digests before any object download."""
import argparse
import json
import os
from pathlib import Path
import re
import sys
import urllib.request

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import github_identity, require
from common import utc, write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    identity = github_identity()
    repo = os.environ["GITHUB_REPOSITORY"]
    require(repo == "tharunekam/math-work", "Wrong repository")
    token = os.environ["GH_TOKEN"]
    base = "https://api.github.com/repos/" + repo
    def get(path):
        request = urllib.request.Request(base + path, headers={"Authorization": "Bearer " + token,
            "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
        with urllib.request.urlopen(request, timeout=60) as response:
            return json.loads(response.read())
    run = get("/actions/runs/" + identity["run_id"])
    require(str(run["run_attempt"]) == identity["run_attempt"] and run["head_sha"] == identity["control_commit"],
            "GitHub run/attempt/head binding changed")
    require(run["path"].split("@")[0] == ".github/workflows/erdos128-full-shards-session-82f0.yml", "Unexpected workflow")
    response = get("/actions/runs/" + identity["run_id"] + "/artifacts?per_page=100")
    require(response["total_count"] <= 100, "Unexpected artifact pagination")
    expected = {"e12882full-" + part + "-" + shard + "-" + identity["run_id"] + "-" + identity["run_attempt"]:
                part + "-" + shard for shard in tuple(f"s{i:02d}" for i in range(16)) for part in ("receipt", "objects")}
    selected = {}
    for artifact in response["artifacts"]:
        if artifact["name"] not in expected:
            continue
        key = expected[artifact["name"]]
        require(key not in selected and not artifact["expired"], "Duplicate or expired artifact")
        require(0 < artifact["size_in_bytes"] < 100_000_000, "Artifact exceeds the reviewed download budget")
        require(re.fullmatch(r"sha256:[a-f0-9]{64}", artifact.get("digest", "")), "Missing original artifact digest")
        require(str(artifact["workflow_run"]["id"]) == identity["run_id"] and
                artifact["workflow_run"]["head_sha"] == identity["control_commit"], "Artifact belongs to another run")
        selected[key] = artifact
    require(set(selected) == set(expected.values()), "Missing required same-run artifact")
    write_json(args.output, {"identity": identity, "repository": repo, "observed_at_utc": utc(),
                            "run": run, "artifacts": selected})
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8") as out:
        for key, value in sorted(selected.items()):
            out.write(key.replace("-", "_") + "=" + str(value["id"]) + "\n")
    print(json.dumps({key: {k: value[k] for k in ("id", "name", "size_in_bytes", "digest")}
                      for key, value in selected.items()}, sort_keys=True))


if __name__ == "__main__":
    main()
