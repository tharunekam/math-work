"""Read and checkpoint a single original Actions artifact against its committed physical sources."""
import argparse
import json
from pathlib import Path
import re
import subprocess

from checkpoint_originals import stage
import read_official_lanes as early
from read_original_progress import collect
import read_replacement_lanes as regional


def transient_repository(repository, scratch_repository):
    """Reuse local Git objects and write any missing promisor objects only in scratch."""
    if not scratch_repository.exists():
        subprocess.run(["git", "init", "--bare", "--quiet", str(scratch_repository)], check=True)
    git = ["git", "--git-dir=" + str(scratch_repository)]
    config = {
        "remote.origin.url": "https://github.com/tharunekam/math-work.git",
        "remote.origin.promisor": "true",
        "remote.origin.partialclonefilter": "blob:none",
    }
    for name, value in config.items():
        subprocess.run(git + ["config", name, value], check=True)
    objects = subprocess.check_output(
        ["git", "-C", str(repository), "rev-parse", "--path-format=absolute", "--git-path", "objects"],
        text=True,
    ).strip()
    (scratch_repository / "objects/info/alternates").write_text(objects + "\n")
    return scratch_repository


def verify_and_checkpoint(artifact, repository, cache, output):
    name = artifact["name"]
    match = re.fullmatch(r"w113-physical-c(4|8)-lane\d+-" + regional.HEAD, name)
    if match:
        region, run = int(match.group(1)), regional.RUN
    elif re.fullmatch(r"w113-early-c00-lane-\d+-" + early.HEAD, name):
        region, run = 0, early.RUN
    else:
        raise ValueError("The artifact must come from an original physical proof checker")
    verified = collect(repository, cache, [region], {run: [artifact]})
    row, = verified["receipts"]
    assert row["artifact"]["id"] == artifact["id"]
    output.mkdir(parents=True, exist_ok=True)
    summary = stage(verified, cache, output, seen=set())
    return {
        "id": artifact["id"],
        "region": region,
        "lane": row["lane"],
        "accepted": summary["new_accepted"],
        "proofs": verified["accepted_proofs"],
        "reductions": verified["accepted_reductions"],
        "issues": summary["new_nonpositive"],
        "digest": artifact["digest"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ("original_metadata", "repository", "scratch_repository", "cache", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    artifact = json.loads(args.original_metadata.read_bytes())
    repository = transient_repository(args.repository, args.scratch_repository)
    print(json.dumps(verify_and_checkpoint(artifact, repository, args.cache, args.output)))
