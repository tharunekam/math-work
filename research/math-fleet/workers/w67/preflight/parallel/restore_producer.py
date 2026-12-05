"""Resolve one versioned membership artifact, handing off the exact checked TSV bytes."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import importlib.util

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("pinned_census", HERE / "census.py")
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)


def fetch(source, out):
    request = census.source_request(source)
    run, attempt = request["run"], request["attempt"]
    repo = os.environ["GITHUB_REPOSITORY"]
    if repo != "tharunekam/math-work":
        raise ValueError("Unexpected producer Actions repository")
    tag = f"w67-census-members-{run}-{attempt}"
    route = f"repos/{repo}/actions/runs/{run}/attempts/{attempt}"
    record = json.loads(subprocess.check_output(["gh", "api", route]))
    if (record.get("id") != run or record.get("run_attempt") != attempt
            or record.get("status") != "completed" or record.get("conclusion") != "success"
            or record.get("repository",{}).get("full_name") != repo
            or record.get("path") != ".github/workflows/w67-census-members.yml"
            or record.get("head_branch") != "research/math-fleet/w67"):
        raise ValueError("Requested attempt is not a completed successful W67 census producer")
    with tempfile.TemporaryDirectory() as directory:
        subprocess.run(["gh", "run", "download", str(run), "-R", repo, "--name", tag, "--dir", directory], check=True)
        manifest, checksum = census.pin_manifest(Path(directory), request)
        out.mkdir(parents=True, exist_ok=False)
        for name in ("summary.json", "heads.tsv"):
            shutil.copyfile(Path(directory)/name, out/name)
    with open(os.environ["GITHUB_OUTPUT"],"a") as f:
        f.write(f"heads_sha256={checksum}\n")
    print(f"Resolved {tag}, {len(manifest)} distinct PR/head pairs, TSV SHA256 {checksum}",flush=True)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--request",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    args=p.parse_args()
    fetch(args.request,args.out)
