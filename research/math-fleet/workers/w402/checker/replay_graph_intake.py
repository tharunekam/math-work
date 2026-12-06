"""Revalidate the six original clean checker receipts with the publisher staging parser."""
import hashlib
import json
from pathlib import Path
import subprocess

from build_stock_intake import build


def original(endpoint, filename):
    with filename.open("wb") as out:
        subprocess.run(["gh", "api", "repos/tharunekam/math-work/" + endpoint], stdout=out, check=True, timeout=150)


def main():
    worker = Path(__file__).resolve().parents[1]
    out = Path("intake-regression")
    out.mkdir()
    results = []
    for label, suffix in [("pair", "two-reductions"), ("far", "four-far-files")]:
        reg = json.loads((worker / ("publication/READY_FOR_PUBLISH-" + suffix + ".json")).read_bytes())
        branch = reg["official_checker"]
        artifact = branch["archive"]
        run = reg["intake"]["run"]
        folder = out / label
        folder.mkdir()
        source = folder / "original.zip"
        meta = folder / "archive.json"
        run_file = folder / "run.json"
        jobs = folder / "jobs.json"
        original("actions/artifacts/" + str(artifact["id"]) + "/zip", source)
        original("actions/artifacts/" + str(artifact["id"]), meta)
        original("actions/runs/" + str(run), run_file)
        original("actions/runs/" + str(run) + "/jobs?per_page=100", jobs)
        if "sha256:" + hashlib.sha256(source.read_bytes()).hexdigest() != artifact["sha256"]:
            raise ValueError("original signed checker archive differs")
        manifest = build(worker, label, source, meta, run_file, jobs, folder / "staged")
        expected = {r["path"]: r for r in reg["original_clean_receipts"]}
        if set(expected) != set(r["path"] for r in manifest["files"]):
            raise ValueError("missing original signed theorem")
        for row in manifest["files"]:
            ref = expected[row["path"]]
            if any(row[key] != ref[key] for key in ["blob", "sha256", "receipt_sha256"]):
                raise ValueError("staged source or original checker receipt changed")
            results.append({key: row[key] for key in ["path", "blob", "sha256", "receipt_sha256", "checker_job"]})
    if len(results) != 6:
        raise ValueError("incomplete signed packet")
    (out / "verified.json").write_text(json.dumps(results, indent=2) + "\n")
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
