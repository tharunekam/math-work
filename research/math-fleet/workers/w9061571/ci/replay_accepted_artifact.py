"""Replay the exact accepted worker artifact through GitHub's read-only Actions API."""

import argparse
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


REPOSITORY = "tharunekam/math-work"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def api(path):
    return json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{REPOSITORY}/{path}"], timeout=120,
    ))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path)
    options = parser.parse_args()
    worker = Path(__file__).resolve().parents[1]
    request = json.loads(options.request.read_bytes())
    pins = json.loads((worker / "official-checks.json").read_bytes())
    pin = pins[request["check"]]
    require(pin["role"] == "fork", "A clean-fork checker is required")
    artifact_id = request["artifact_id"]
    require(type(artifact_id) is int and artifact_id > 0, "Invalid original artifact ID")
    expected_digest = request["sha256"]
    require(re.fullmatch(r"[0-9a-f]{64}", expected_digest), "Invalid SHA-256")
    run = api(f"actions/runs/{pin['run']}")
    job = api(f"actions/jobs/{pin['job']}")
    artifact = api(f"actions/artifacts/{artifact_id}")
    require(run["id"] == pin["run"] and run["head_sha"] == pin["worker"], "Unexpected run")
    require(job["id"] == pin["job"] and job["run_id"] == pin["run"], "Unexpected job")
    require(run["run_attempt"] == request["attempt"], "Changed original run attempt")
    require(run["status"] == job["status"] == "completed", "Original run still active")
    require(run["conclusion"] == job["conclusion"] == "success", "Original job did not pass")
    require(artifact["id"] == artifact_id and not artifact["expired"], "Original artifact unavailable")
    require(artifact["workflow_run"]["head_sha"] == pin["worker"], "Unexpected artifact worker")
    require(artifact["workflow_run"]["id"] == pin["run"], "Unexpected artifact run")
    require(artifact["name"] == request["artifact_name"], "Unexpected artifact name")
    require(artifact["digest"] == "sha256:" + expected_digest, "Original API digest mismatch")

    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        archive = directory / "original-artifact.zip"
        with archive.open("wb") as file:
            subprocess.run(
                ["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{artifact_id}/zip"],
                check=True, stdout=file, timeout=240,
            )
        raw = archive.read_bytes()
        require(len(raw) == artifact["size_in_bytes"], "Original artifact size mismatch")
        require(hashlib.sha256(raw).hexdigest() == expected_digest, "Transport digest mismatch")
        out = directory / "accepted"
        subprocess.run(
            [sys.executable, str(worker / "verify_official.py"), str(archive),
             expected_digest, request["check"], str(out)], check=True,
        )
        receipt_bytes = (out / "replay-receipt.json").read_bytes()
        receipt = json.loads(receipt_bytes)
        require(receipt["run"] == pin["run"] and receipt["job"] == pin["job"], "Receipt pin mismatch")
        print("W9061571_RECEIPT " + base64.b64encode(receipt_bytes).decode("ascii"))
        chunk_size = 3072
        count = (len(raw) + chunk_size - 1) // chunk_size
        print("W9061571_ARTIFACT " + json.dumps({
            "artifact_id": artifact_id, "bytes": len(raw), "sha256": expected_digest,
            "chunks": count, "run": pin["run"], "job": pin["job"], "attempt": request["attempt"],
        }, separators=(",", ":")))
        for index in range(count):
            encoded = base64.b64encode(raw[index * chunk_size:(index + 1) * chunk_size]).decode("ascii")
            print(f"W9061571_ZIP {index}/{count} {encoded}")


if __name__ == "__main__":
    main()
