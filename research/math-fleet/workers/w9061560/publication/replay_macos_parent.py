"""Recover a verified original Green macOS parent ZIP and its exact stock verdict."""
import argparse
import base64
import hashlib
import io
import json
import re
import subprocess
from pathlib import Path
from zipfile import ZipFile

from verify_receipt import MAC_BASE, MAC_FORK, MAC_ROLES, MAC_RUN, MAC_TARGET, MAC_WORKER, require, verify

REPO = "tharunekam/math-work"


def api(path):
    return json.loads(subprocess.check_output(["gh", "api", f"repos/{REPO}/{path}"], timeout=120))


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("request", type=Path)
    args.add_argument("custody", choices=sorted(MAC_ROLES))
    args.add_argument("--one-role", action="store_true", help="Replay one completed original role while its independent peer is running")
    cfg = args.parse_args()
    rows = json.loads(cfg.request.read_bytes())
    expected_roles = {cfg.custody} if cfg.one_role else set(MAC_ROLES)
    require(set(rows) == expected_roles, "Input role bindings differ from the selected replay")
    row = rows[cfg.custody]
    require(set(row) == {"id", "sha256", "attempt"}, "Unexpected archive input")
    require(type(row["id"]) is int and row["id"] > 0 and row["attempt"] == 1, "Invalid archive coordinates")
    require(re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None, "Expected SHA-256")
    job_id = MAC_ROLES[cfg.custody][2]
    run = api(f"actions/runs/{MAC_RUN}")
    attempt_jobs = api(f"actions/runs/{MAC_RUN}/attempts/1/jobs?per_page=100")
    require(attempt_jobs["total_count"] == len(attempt_jobs["jobs"]) == len(MAC_ROLES),
            "Incomplete original two-role attempt")
    matched = [j for j in attempt_jobs["jobs"] if j["id"] == job_id]
    require(len(matched) == 1, "Missing or repeated original job")
    job = matched[0]
    artifact = api(f"actions/artifacts/{row['id']}")
    require((run["id"], run["head_sha"], run["run_attempt"]) == (MAC_RUN, MAC_WORKER, 1), "Original run")
    if not cfg.one_role:
        require(run["status"] == "completed" and run["conclusion"] == "success", "Both original roles must pass")
    require((job["id"], job["run_id"], job["head_sha"], job.get("run_attempt", 1)) ==
            (job_id, MAC_RUN, MAC_WORKER, 1), "Original job")
    require(job["status"] == "completed" and job["conclusion"] == "success", "Original job result")
    require(job["name"] == "Original checker on the " + cfg.custody + " reduction", "Role name")
    require(artifact["name"] == f"w9061560-parent-macos-{cfg.custody}-{MAC_WORKER}-1", "Artifact name")
    require(artifact["workflow_run"]["id"] == MAC_RUN and artifact["workflow_run"]["head_sha"] == MAC_WORKER,
            "Artifact workflow")
    require(not artifact["expired"] and artifact["id"] == row["id"] and
            artifact["digest"] == "sha256:" + row["sha256"], "Artifact identity")
    require(0 < artifact["size_in_bytes"] <= 8 * 1024 * 1024, "Expected a compact stock receipt")
    raw = subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/artifacts/{row['id']}/zip"], timeout=180)
    require(len(raw) == artifact["size_in_bytes"] and hashlib.sha256(raw).hexdigest() == row["sha256"],
            "Original ZIP transport")
    worker = Path(__file__).resolve().parents[1]
    source = (worker / "partition" / MAC_TARGET).read_bytes()
    receipt = verify(raw, row["sha256"], source, MAC_TARGET, MAC_WORKER, MAC_BASE,
                     MAC_FORK if cfg.custody == "clean-fork" else None, cfg.custody)
    with ZipFile(io.BytesIO(raw)) as archive:
        require(not archive.read("lint.stderr").strip(), "Lint diagnostic")
        verdict = json.loads(archive.read("verdict.json"))
        require(verdict["prerequisite"] ==
                "reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean", "Registered prerequisite")
    receipt.update(artifact=row["id"], artifact_name=artifact["name"], job_url=job["html_url"])
    packed = json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode("utf-8")
    print("W9061560_RECEIPT " + base64.b64encode(packed).decode("ascii"))
    stride = 3072
    chunks = (len(raw) + stride - 1) // stride
    print("W9061560_ARTIFACT " + json.dumps({"id": row["id"], "sha256": row["sha256"],
          "bytes": len(raw), "chunks": chunks, "run": MAC_RUN, "job": job_id, "custody": cfg.custody}))
    for i in range(chunks):
        text = base64.b64encode(raw[i * stride:(i + 1) * stride]).decode("ascii")
        print(f"W9061560_ZIP {i}/{chunks} {text}")


if __name__ == "__main__":
    main()
