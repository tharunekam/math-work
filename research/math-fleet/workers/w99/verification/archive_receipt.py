"""Record a hash-verified checker artifact on W99, even if the interactive run ends."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
from zipfile import ZipFile

WORKER = Path("research/math-fleet/workers/w99")
REPOSITORY = "tharunekam/math-work"


def archive(raw, expected, case, commit, run, attempt, target, folder, output):
    if hashlib.sha256(raw).hexdigest() != expected:
        raise ValueError("Artifact SHA-256 differs from GitHub's digest")
    with ZipFile(io.BytesIO(raw)) as z:
        archived_commit = z.read("evidence-commit").decode().strip()
        if archived_commit != commit:
            raise ValueError("Artifact came from a different evidence commit")
        source_path = WORKER / folder / (target + ".lean")
        source = subprocess.check_output(["git", "show", f"{commit}:{source_path}"])
        digest = hashlib.sha256(source).hexdigest()
        recorded = z.read("input.sha256").decode().split()
        if recorded != [digest, f"canonical/proofs/{target}.lean"]:
            raise ValueError("Receipt input differs from the original candidate")
        verdict = json.loads(z.read("verdict.json"))
        exit_status = int(z.read("exit"))
        if verdict.get("problem") != target or (verdict.get("verdict") == "accepted") != (exit_status == 0):
            raise ValueError("Receipt target or exit status is inconsistent")
        output.mkdir(parents=True, exist_ok=True)
        (output / "receipt.zip").write_bytes(raw)
        (output / "verdict.json").write_bytes(z.read("verdict.json"))
        record = dict(case=case, run=run, attempt=attempt, commit=commit,
                      source=str(source_path), source_sha256=digest,
                      artifact_sha256=expected, checker_exit=exit_status,
                      url=f"https://github.com/{REPOSITORY}/actions/runs/{run}",
                      checker_command=f'OMA_FC="$GITHUB_WORKSPACE/formal" OMA_CHECK_GIT_SOURCE=1 bash tools/check.sh proofs/{target}.lean "$GITHUB_WORKSPACE/results/verdict.json"')
        (output / "record.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    for name in ("case","target","folder","commit","run","attempt"):
        ap.add_argument(name)
    args = ap.parse_args()
    if os.environ.get("GITHUB_REPOSITORY") != REPOSITORY:
        raise SystemExit("Unexpected repository")
    name = f"w99-{args.case}-{args.commit}-{args.attempt}"
    endpoint = f"repos/{REPOSITORY}/actions/runs/{args.run}/artifacts?per_page=100"
    listed = json.loads(subprocess.check_output(["gh","api",endpoint]))["artifacts"]
    match = next((entry for entry in listed if entry["name"] == name), None)
    if not match:
        print("No completed checker receipt was uploaded for this job.")
        raise SystemExit(0)
    expected = match["digest"].removeprefix("sha256:")
    raw = subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{match['id']}/zip"])
    with ZipFile(io.BytesIO(raw)) as z:
        if not {"verdict.json", "exit"}.issubset(z.namelist()):
            print("Checker exited before writing a verdict. The artifact remains on the workflow.")
            raise SystemExit(0)
    dest = WORKER / "verification/hosted-receipts" / args.run / args.attempt / args.case
    archive(raw, expected, args.case, args.commit, args.run, args.attempt, args.target, args.folder, dest)
