"""Inspect two fixed failed original artifacts. No Lean or proof acceptance."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request

FREEZE = "7103621562b4884684f00891312fe7025918d359"
READER_SHA = "615cc1234b242a26767e1425bed0bcaf08c62276264f1e39e8357782a0ccc602"
BASE = Path("verification/e107-reduced-9538/session-5a57/source-clean")
WORKFLOW = Path(".github/workflows/e107-quadrant-failure-inspection-5a57.yml")
API = "https://api.github.com/repos/tharunekam/math-work"
CASES = {
    3: {"binding": "9fa40bbc26d7393694e6cf0540fe886533b6ecea6bec781385d414acd7d1d9ab",
        "run": 49228841748, "job": 151447718222, "artifact": 16724023369, "size": 60090,
        "sha256": "25393be5cef7976d05fef6b77ed8ea64b7365f9b8d9ec593efb593424d9f73a1"},
    4: {"binding": "7a68c159dab7e6d7b77e5a058e53c0ca5ddbaa0d80914872242b3a8c76d75525",
        "run": 49228841789, "job": 151447718397, "artifact": 16725300105, "size": 57861,
        "sha256": "41b5ca3db91ed1e5e0f82dd3131d9a251184f2d8f8888aeedfe7783db4c90814"},
}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--quadrant", type=int, choices=(3, 4), required=True)
    cli.add_argument("--frozen", type=Path, required=True)
    cli.add_argument("--output", type=Path, required=True)
    args = cli.parse_args()
    q, frozen, output = args.quadrant, args.frozen.resolve(), args.output.resolve()
    need(not output.exists(), "Evidence output must be fresh")
    output.mkdir(parents=True)
    case = CASES[q]
    result = {"schema": "e107-original-failure-inspection/v1", "quadrant": q,
              "session": "sess-20261214-0558-5a57", "evidence_authenticated": False,
              "accepted_native_quadrant": False, "official_stock_accepted": False,
              "root_problem_proved": False, "publication_performed": False, "lean_executed": False,
              "failure": None, "freeze_commit": FREEZE, "case": case,
              "inspection_head": os.environ.get("GITHUB_SHA"), "inspection_run_id": os.environ.get("GITHUB_RUN_ID"),
              "inspection_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    token = os.environ.get("GH_TOKEN")
    opener = urllib.request.build_opener(NoRedirect())
    headers = {"Authorization": "Bearer " + (token or ""), "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "e107-fixed-failure-inspection"}

    def get_json(url, filename):
        need(url.startswith(API + "/"), "Unexpected API origin")
        with opener.open(urllib.request.Request(url, headers=headers), timeout=60) as response:
            data = response.read(2 * 1024**2 + 1)
        need(len(data) <= 2 * 1024**2, "Oversized API response")
        (output / filename).write_bytes(data)
        return json.loads(data)

    try:
        need(token, "Missing read-only GitHub token")
        runner = Path(subprocess.check_output(["git", "-C", str(Path(__file__).resolve().parent),
                       "rev-parse", "--show-toplevel"], text=True).strip())
        need(subprocess.check_output(["git", "-C", str(runner), "rev-parse", "HEAD"], text=True).strip()
             == os.environ["GITHUB_SHA"], "Wrong actual inspection controls checkout")
        result["inspection_controls"] = {}
        for path in (Path(__file__).resolve(), runner / WORKFLOW):
            rel = path.relative_to(runner)
            data = path.read_bytes()
            need(subprocess.check_output(["git", "-C", str(runner), "show", "HEAD:" + rel.as_posix()])
                 == data, "Executing inspection control differs from its commit")
            target = output / "inspection-controls" / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            result["inspection_controls"][rel.as_posix()] = {"bytes": len(data), "sha256": sha(data)}
        need(subprocess.check_output(["git", "-C", str(frozen), "rev-parse", "HEAD"], text=True).strip()
             == FREEZE, "Wrong frozen reader checkout")
        reader = frozen / BASE / "audit_artifact.py"
        binding_path = frozen / BASE / f"actual-runs-v2/quadrant{q}/binding.json"
        need(sha(reader.read_bytes()) == READER_SHA and sha(binding_path.read_bytes()) == case["binding"],
             "Frozen reader or binding bytes differ")
        binding = json.loads(binding_path.read_bytes())
        need(binding["quadrant"] == q and binding["run_id"] == case["run"]
             and binding["job_id"] == case["job"] and binding["run_attempt"] == 1, "Wrong frozen actual binding")
        run = get_json(f'{API}/actions/runs/{case["run"]}', "run-final.json")
        jobs = get_json(f'{API}/actions/runs/{case["run"]}/attempts/1/jobs?per_page=100', "jobs-final.json")
        artifact = get_json(f'{API}/actions/artifacts/{case["artifact"]}', "artifact-final.json")
        need(run["id"] == case["run"] and run["run_attempt"] == 1 and run["head_sha"] == binding["head_sha"]
             and run["head_branch"] == binding["branch"] and run["event"] == "push"
             and run["workflow_id"] == binding["workflow_id"]
             and run["repository"]["full_name"] == run["head_repository"]["full_name"] == "tharunekam/math-work"
             and run["status"] == "completed" and run["conclusion"] == "failure", "Original failure run identity differs")
        need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong jobs inventory")
        job = jobs["jobs"][0]
        need(job["id"] == case["job"] and job["run_id"] == case["run"] and job["run_attempt"] == 1
             and job["head_sha"] == binding["head_sha"] and job["head_branch"] == binding["branch"]
             and job["status"] == "completed" and job["conclusion"] == "failure", "Original failed job differs")
        need(artifact["id"] == case["artifact"] and artifact["expired"] is False
             and artifact["size_in_bytes"] == case["size"] and artifact["digest"] == "sha256:" + case["sha256"]
             and artifact["name"] == f'e107-quadrant{q}-source-clean-5a57-{case["run"]}-1',
             "Original fixed artifact identity differs")
        aw = artifact["workflow_run"]
        need(aw["id"] == case["run"] and aw["head_sha"] == binding["head_sha"] and aw["head_branch"] == binding["branch"]
             and aw["repository_id"] == run["repository"]["id"]
             and aw["head_repository_id"] == run["head_repository"]["id"], "Artifact origin differs")
        try:
            response = opener.open(urllib.request.Request(
                f'{API}/actions/artifacts/{case["artifact"]}/zip', headers=headers), timeout=60)
        except urllib.error.HTTPError as error:
            need(error.code in (302, 303), "Original archive did not redirect")
            target = error.headers["Location"]
            error.close()
            parsed = urllib.parse.urlsplit(target)
            need(parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password,
                 "Invalid original artifact redirect")
            # No GitHub token is sent to the signed download host.
            response = urllib.request.urlopen(urllib.request.Request(
                target, headers={"User-Agent": headers["User-Agent"]}), timeout=60)
        with response:
            data = response.read(case["size"] + 1)
        need(len(data) == case["size"] and sha(data) == case["sha256"], "Original ZIP bytes differ")
        zip_path = output / "original.zip"
        zip_path.write_bytes(data)
        spec = importlib.util.spec_from_file_location("frozen_original_artifact_reader", reader)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        archive = module.Archive(zip_path, artifact)
        try:
            (output / "original-file-identities.json").write_text(json.dumps(archive.hashes, indent=2, sort_keys=True) + "\n")
            receipt = archive.data("receipt.json")
            need(receipt["complete"] is False and receipt["quadrant_proved"] is False
                 and receipt["failure"] is not None, "Original receipt does not describe failure")
            last = receipt["commands"][-1]
            need(last["label"] == "native-OMAReductions.R_Erdos107_erdos_107_R1_H1_R1-compiler",
                 "Unexpected original failing command")
            for kind in ("stdout", "stderr"):
                name = last[kind]
                need(name == "raw/" + last["label"] + "." + kind
                     and archive.hashes[name]["sha256"] == last[kind + "_sha256"], "Original diagnostic identity differs")
            exported = 0
            for name in archive.files:
                if ".olean" in name:
                    continue
                raw = archive.read(name, 2 * 1024**2)
                raw.decode("utf-8")
                dest = output / "original-text" / module.safe_name(name)
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(raw)
                exported += 1
            result["original_diagnostics"] = {
                "label": last["label"], "exit_code": last["exit_code"], "receipt_failure": receipt["failure"],
                "stdout": archive.read(last["stdout"], 2 * 1024**2).decode(),
                "stderr": archive.read(last["stderr"], 2 * 1024**2).decode()}
            result["original_text_file_count"] = exported
            result["archive_identity"] = archive.identity
        finally:
            archive.z.close()
        controls = {"request": frozen / BASE / f"quadrant{q}.request.json",
                    "driver": frozen / BASE / "check.py",
                    "workflow": frozen / f".github/workflows/e107-quadrant{q}-5a57.yml"}
        argv = [sys.executable, "-I", str(reader), "--zip", str(zip_path), "--run", str(output / "run-final.json"),
                "--jobs", str(output / "jobs-final.json"), "--artifact", str(output / "artifact-final.json"),
                "--binding", str(binding_path), "--binding-sha256", case["binding"],
                "--report", str(output / "unchanged-reader-rejection.json")]
        for key, path in controls.items():
            argv.extend(["--" + key, str(path)])
        result["reader_argv"] = argv
        with (output / "reader.stdout").open("wb") as out, (output / "reader.stderr").open("wb") as err:
            process = subprocess.run(argv, stdout=out, stderr=err, timeout=120,
                                     env={k: v for k, v in os.environ.items()
                                          if k not in {"GH_TOKEN", "GITHUB_TOKEN", "ACTIONS_RUNTIME_TOKEN"}})
        rejection = json.loads((output / "unchanged-reader-rejection.json").read_bytes())
        need(process.returncode == 1 and rejection["accepted_native_quadrant"] is False
             and rejection["failure"] == "Original run did not succeed", "Unchanged success reader did not reject")
        result["reader_exit_code"] = process.returncode
        result["unchanged_reader_rejected_failed_run"] = True
        for key, path in {"reader": reader, "binding": binding_path, **controls}.items():
            shutil.copyfile(path, output / ("frozen-" + key + path.suffix))
        result["evidence_authenticated"] = True
        print("FAILED_COMPILER_RAW " + json.dumps(result["original_diagnostics"], sort_keys=True), flush=True)
    except Exception as error:
        result["failure"] = str(error)
    finally:
        (output / "inspection.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
        print("FAILURE_INSPECTION_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    return 0 if result["evidence_authenticated"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
