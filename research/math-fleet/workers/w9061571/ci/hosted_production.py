"""Validate the accepted three-file intake with the selected real main and worker Git commits."""

import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys


def require(value, message):
    if not value:
        raise ValueError(message)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    parser.add_argument("accepted_checkout", type=Path)
    parser.add_argument("production_checkout", type=Path)
    args = parser.parse_args()
    request = json.loads(args.request.read_bytes())
    accepted = args.accepted_checkout.resolve()
    current = args.production_checkout.resolve()
    worker = accepted / "research/math-fleet/workers/w9061571"
    receipt_worker = request["receipt_worker"]
    main_commit = request["main"]
    for sha in (receipt_worker, main_commit):
        require(re.fullmatch(r"[0-9a-f]{40}", sha), "Invalid Git pin")
    require(git(accepted, "rev-parse", "HEAD").decode().strip() == receipt_worker, "Wrong receipt checkout")
    require(git(current, "rev-parse", "HEAD").decode().strip() == main_commit, "Wrong production checkout")
    pin = json.loads((worker / "official-checks.json").read_bytes())[request["check"]]
    require(pin["role"] == "fork", "Intake requires a genuine clean-fork check")
    original = worker / "stock" / str(pin["run"])
    replay = json.loads((original / "replay-receipt.json").read_bytes())
    require(replay["run"] == pin["run"] and replay["job"] == pin["job"], "Wrong accepted run")
    require(replay["artifact_sha256"] == request["artifact_sha256"], "Different artifact")
    require(
        hashlib.sha256((original / "verdict.json").read_bytes()).hexdigest() == replay["verdict_sha256"],
        "Different verdict bytes",
    )
    local = worker / "accepted/fork"
    local.parent.mkdir(exist_ok=True)
    local.symlink_to(original, target_is_directory=True)
    base = worker / "intake-base"
    base.mkdir()
    local_git = git(current, "rev-parse", "--absolute-git-dir").decode().strip()
    (base / "repo.git").symlink_to(local_git, target_is_directory=True)
    (base / "main.txt").write_text(main_commit + "\n")
    shutil.copyfile(current / "tools/oma_publish.py", base / "oma_publish.py")
    shutil.copyfile(current / "verification/oma-publication/ready.json", base / "ready.json")
    subprocess.run(
        [sys.executable, str(worker / "production_intake.py"), receipt_worker], check=True,
    )
    row_bytes = (worker / "intake/row.json").read_bytes()
    valid = json.loads((worker / "intake/production-validated.json").read_bytes())
    require(valid["main"] == main_commit and valid["worker"] == receipt_worker, "Unexpected intake base")
    require(valid["real_archive_candidate"] == "passed", "Original publisher rejected the candidate")
    before = json.loads((base / "ready.json").read_bytes())
    after = json.loads((worker / "intake/ready.json").read_bytes())
    row = json.loads(row_bytes)
    require(after["files"] == before["files"] + [row], "Existing manifest rows changed")
    require({k:v for k,v in after.items() if k!="files"} ==
            {k:v for k,v in before.items() if k!="files"}, "Existing manifest metadata changed")
    require(row["receipt_source_commit"] == receipt_worker, "Receipt source changed")
    require(row["source_commit"] == pin["worker"], "Checked source changed")
    print("W9061571_PRODUCTION " + json.dumps(valid, separators=(",", ":")))
    print("W9061571_ROW " + base64.b64encode(row_bytes).decode("ascii"))


if __name__ == "__main__":
    main()
