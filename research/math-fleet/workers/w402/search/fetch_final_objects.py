"""Verify the original five Windows kernel archives before the portable final import."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import zipfile


def api(endpoint):
    return subprocess.check_output(["gh", "api", "repos/tharunekam/math-work/" + endpoint])


def main(index, destination):
    spec = json.loads(index.read_bytes())
    run = json.loads(api("actions/runs/" + str(spec["run"])))
    if (run["head_sha"] != spec["worker"] or run["head_branch"] != "research/math-fleet/w402"
            or run["path"] != ".github/workflows/w402-explicit-pages.yml"):
        raise ValueError("original kernel run identity differs")
    jobs = json.loads(api(f"actions/runs/{run['id']}/jobs?per_page=100"))["jobs"]
    if [r["distance"] for r in spec["originals"]] != list(range(2, 7)):
        raise ValueError("expected all five distance certificates")
    destination.mkdir(parents=True, exist_ok=True)
    for case in spec["originals"]:
        task = next(j for j in jobs if j["id"] == case["job"])
        if task["conclusion"] != "success" or task["run_id"] != run["id"]:
            raise ValueError("an original distance job has no successful conclusion")
        artifact = json.loads(api("actions/artifacts/" + str(case["artifact"])))
        name = f"w402-complete-distance-{case['distance']}-{run['id']}"
        if (artifact["name"] != name or artifact["workflow_run"]["id"] != run["id"]
                or artifact["digest"] != case["artifact_digest"] or artifact["expired"]):
            raise ValueError("original artifact identity differs: " + name)
        raw = api(f"actions/artifacts/{case['artifact']}/zip")
        if (len(raw) != case["artifact_bytes"]
                or "sha256:" + hashlib.sha256(raw).hexdigest() != case["artifact_digest"]):
            raise ValueError("downloaded object ZIP differs: " + name)
        out = destination / name
        out.mkdir()
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            contents = archive.namelist()
            if (len(set(contents)) != len(contents)
                    or any(p.startswith(("/", "\\")) or ".." in Path(p).parts for p in contents)):
                raise ValueError("unexpected archive paths")
            archive.extractall(out)
        print("W402_FINAL_ARCHIVE", json.dumps({"run": run["id"], "job": task["id"],
              "artifact": artifact["id"], "sha256": artifact["digest"], "members": len(contents)}), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    main(args.index, args.destination)
