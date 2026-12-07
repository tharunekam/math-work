"""Emit a new W102 manifest only when the prior run is terminal and its frontier changed."""
import argparse
import json
import os
from pathlib import Path
import re
import urllib.request
import run


def workflow_runs_for(commit):
    address = f"https://api.github.com/repos/{run.REPOSITORY}/actions/runs?event=push&head_sha={commit}&per_page=100"
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "W102-native-coordinator"}
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    if token:
        headers["Authorization"] = "Bearer " + token
    with urllib.request.urlopen(urllib.request.Request(address, headers=headers), timeout=30) as response:
        data = json.load(response)
    return [row for row in data["workflow_runs"]
            if row["path"].split("@")[0] == ".github/workflows/w102-unpointed-group15.yml"
            and row["head_sha"] == commit and row["head_branch"] == run.BRANCH]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path,
                        help="write a new manifest to this directory")
    args = parser.parse_args()
    head = run.current_head(shallow=False)
    root = Path(run.git("rev-parse", "--show-toplevel").stdout.decode().strip())
    subtree = run.BASE.relative_to(root).as_posix()
    directory = subtree + "/requests"
    files = run.git("ls-tree","-r","--name-only",head,"--",directory).stdout.decode().splitlines()
    expected = [f"{directory}/{i:06}.json" for i in range(1,len(files)+1)]
    if not files or sorted(files) != expected:
        raise SystemExit("Missing initial trigger or noncontiguous requests.")
    previous_path = expected[-1]
    # Explicitly fetch full W102 history in the coordinator checkout before running.
    trigger = run.git("log","-1","--format=%H","--diff-filter=A",head,"--",previous_path).stdout.decode().strip()
    if not re.fullmatch("[0-9a-f]{40}",trigger) or run.git("cat-file","-e",trigger+"^",check=False).returncode:
        raise SystemExit("Fetch complete W102 history to identify the preceding trigger.")
    prior = json.loads(run.git("show",head+":"+previous_path).stdout)
    runs = workflow_runs_for(trigger)
    if len(runs)!=1 or runs[0]["status"]!="completed":
        raise SystemExit("The preceding request has no unique terminal run.")
    tips = {}
    open_lanes = []
    advanced = False
    for lane in range(run.LANES):
        _, state = run.latest(f"{subtree}/results/lane-{lane}",lane,head)
        tips[str(lane)] = {"serial":state["serial"],"state_sha256":run.digest(run.encoded(state))}
        if state["positive"]:
            raise SystemExit("A positive packing needs independent verification.")
        if state["pending"]:
            open_lanes.append(lane)
        advanced |= state["serial"]>prior["lane_tips"][str(lane)]["serial"]
    if not advanced or not open_lanes:
        raise SystemExit("No new mathematical frontier requiring resumption.")
    receipt = {"scope":run.MISSION,"source_sha256":run.SOLVER,"catalogue_sha256":run.CATALOGUE,
               "lane_tips":tips,"previous_trigger":trigger,"previous_run":runs[0]["id"],
               "snapshot":head,"open_lanes":open_lanes}
    destination = args.output / f"{len(files)+1:06}.json"
    with destination.open("xb") as stream:
        stream.write(run.encoded(receipt))
    print(destination)


if __name__ == "__main__":
    main()
