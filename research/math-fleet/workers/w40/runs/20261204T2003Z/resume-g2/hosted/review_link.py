"""Bind a completed GitHub-hosted standalone root to all downloaded semantic receipts."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

RUN = 47439512078
REPO = "tharunekam/math-work"
PINNED_BLOB = "bbf68921225f11cb14b6ef57171b2ef4841fdd2f"
AXIOM_OUTPUT = "'W40Complete.solution' depends on axioms: [propext, Classical.choice, Quot.sound]"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    args = argparse.ArgumentParser(description=__doc__)
    for name in ("snapshot", "zips", "build", "output"):
        args.add_argument(name, type=Path)
    args = args.parse_args()
    details = json.loads(args.snapshot.read_bytes())[str(RUN)]
    artifact, = [a for a in details["artifacts"] if a["name"].startswith("w40-complete-")]
    job, = [j for j in details["jobs"] if not j["name"].startswith("geometry (")]
    assert job["conclusion"] == "success" and job["status"] == "completed"
    assert artifact["workflow_run"]["id"] == RUN
    zipped = args.zips / (str(artifact["id"]) + ".zip")
    zip_hash = digest(zipped.read_bytes())
    assert artifact["size_in_bytes"] == zipped.stat().st_size
    assert artifact["digest"] == "sha256:" + zip_hash
    with ZipFile(zipped) as z:
        data = {Path(key).name: z.read(key) for key in z.namelist() if not key.endswith("/")}
    for name in ("Complete.lean", "Cover.lean", "complete-receipt.json"):
        assert name in data
    receipt = json.loads(data["complete-receipt.json"])
    assert receipt["standalone"] is True and receipt["official_checker"] is False
    assert receipt["reduction_git_blob"] == PINNED_BLOB
    for kind, src in [("root", "Complete.lean"), ("cover", "Cover.lean")]:
        row = receipt[kind]
        assert row["exit_code"] == 0 and row["source_sha256"] == digest(data[src])
        assert "warning:" not in row["stdout"]
    assert receipt["root"]["stdout"].strip() == AXIOM_OUTPUT
    leaves = {p.stem: json.loads(p.read_bytes())["generated_sha256"]
              for p in (args.build / "receipts").glob("n*.json")}
    assert len(leaves) == 150 and leaves == receipt["leaf_sources"]
    assert data["Complete.lean"].count(b"import W40Leafn") == 150
    assert b"theorem solution : W40Exact.H1" in data["Complete.lean"]
    result = {"repository": REPO, "run": RUN, "head_sha": artifact["workflow_run"]["head_sha"],
              "run_url": f"https://github.com/{REPO}/actions/runs/{RUN}",
              "job": job["id"], "job_url": f"https://github.com/{REPO}/actions/runs/{RUN}/job/{job['id']}",
              "job_conclusion": job["conclusion"], "artifact_id": artifact["id"],
              "artifact_url": f"https://github.com/{REPO}/actions/runs/{RUN}/artifacts/{artifact['id']}",
              "artifact_sha256": zip_hash, "bytes": zipped.stat().st_size,
              "files": {name: digest(raw) for name, raw in sorted(data.items())}}
    args.output.mkdir(parents=True, exist_ok=True)
    for key in ("Complete.lean", "Cover.lean", "complete-receipt.json"):
        (args.output / key).write_bytes(data[key])
    (args.output / "github-artifact.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: result[k] for k in ("job", "artifact_id", "artifact_sha256")}))


if __name__ == "__main__":
    main()
