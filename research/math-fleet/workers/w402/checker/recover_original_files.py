"""Recover exact original verdict bytes for all individually accepted files in a clean W402 job."""
import argparse
import base64
import json
from pathlib import Path, PurePosixPath
import subprocess
import zipfile

from build_stock_intake import build, digest


REPOSITORY = "tharunekam/math-work"


def gh_api(endpoint):
    return subprocess.check_output(["gh", "api", "repos/"+REPOSITORY+"/"+endpoint], timeout=120)


def read_json(path):
    return json.loads(path.read_bytes())


def save_metadata(output, name, endpoint):
    data = gh_api(endpoint)
    parsed = json.loads(data)
    path = output / name
    path.write_bytes(data)
    return path, parsed


def recover(worker, package, output):
    output.mkdir(parents=True, exist_ok=True)
    registration = read_json(worker/"publication/stock-intakes.json")[package]
    spec = read_json(worker/registration["manifest"])
    run_id = registration["run"]
    run_path, run = save_metadata(output, "run.json", f"actions/runs/{run_id}")
    jobs_path, jobs = save_metadata(output, "jobs.json", f"actions/runs/{run_id}/jobs?per_page=100")
    job = next(row for row in jobs["jobs"] if row["id"] == registration["job"])
    if (job["status"] != "completed" or job["conclusion"] not in ("success", "failure")
            or run["head_sha"] != registration["worker"]
            or run["repository"]["full_name"] != REPOSITORY):
        raise ValueError("the registered original job has no final applicable outcome")
    name = registration.get("artifact")
    if name is None:
        name = ("w402-two-reductions-" if package == "pair" else "w402-far-steps-") + str(run_id)
    _, archive_list = save_metadata(output, "archives.json", f"actions/runs/{run_id}/artifacts?per_page=100")
    matches = [row for row in archive_list["artifacts"] if row["name"] == name and not row["expired"]]
    if len(matches) != 1:
        raise ValueError("the original named artifact is missing or ambiguous")
    metadata = matches[0]
    meta_path = output/"artifact.json"
    meta_path.write_text(json.dumps(metadata, indent=2)+"\n", encoding="utf-8")
    archive_path = output/"original.zip"
    archive_path.write_bytes(gh_api(f"actions/artifacts/{metadata['id']}/zip"))
    original = archive_path.read_bytes()
    if len(original) != metadata["size_in_bytes"] or "sha256:"+digest(original) != metadata["digest"]:
        raise ValueError("original GitHub archive size or SHA-256 differs")
    accepted = []
    outcomes = []
    with zipfile.ZipFile(archive_path) as archive:
        for index in registration["indices"]:
            file = spec["files"][index]["path"]
            stem = PurePosixPath(file).stem
            exits = [p for p in archive.namelist() if PurePosixPath(p).name == stem+"-checker.exit"]
            verdicts = [p for p in archive.namelist() if PurePosixPath(p).name == stem+"-verdict.json"]
            if len(exits) > 1 or len(verdicts) > 1:
                raise ValueError("original per-file evidence is ambiguous: "+file)
            code = int(archive.read(exits[0])) if exits else None
            receipt = json.loads(archive.read(verdicts[0])) if verdicts else {}
            if receipt and receipt["file"] != file:
                raise ValueError("original verifier returned a different path")
            outcome = {"path":file, "index":index, "exit":code, "verdict":receipt.get("verdict"),
                       "reason":receipt.get("reason"), "errors":receipt.get("errors")}
            outcomes.append(outcome)
            if code == 0 and receipt.get("ok") is True and receipt.get("verdict") == "accepted" and receipt.get("errors") == []:
                accepted.append(index)
    print("W402_ORIGINAL_FILE_OUTCOMES "+json.dumps({"run":run_id,"job":job["id"],"archive":metadata["id"],
          "sha256":metadata["digest"],"outcomes":outcomes},separators=(",",":")),flush=True)
    if not accepted:
        return
    report = build(worker, package, archive_path, meta_path, run_path, jobs_path, output/"verified", accepted)
    for row in report["files"]:
        receipt = (output/"verified"/row["receipt"]).read_bytes()
        print("W402_RESTORED_FILE "+json.dumps({"path":row["path"],"sha256":digest(receipt),
              "base64":base64.b64encode(receipt).decode("ascii")},separators=(",",":")),flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker",type=Path)
    parser.add_argument("package")
    parser.add_argument("output",type=Path)
    recover(**vars(parser.parse_args()))
