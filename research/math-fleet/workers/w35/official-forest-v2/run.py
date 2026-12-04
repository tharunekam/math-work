#!/usr/bin/env python3
"""Run the unmodified official checker on one immutable detached-base candidate."""
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
WORK = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
EVIDENCE, CANDIDATE, BASE, FORMAL, RESULTS = [
    WORK / name for name in ("evidence", "candidate", "checker", "formal", "results")]
MANIFEST = json.loads((HERE / "manifest.json").read_bytes())
PROOF = MANIFEST["candidate"]
SOURCE = MANIFEST["candidate_source"]
EXPECTED = MANIFEST["expected_lint"]
BRANCH = MANIFEST["worker_ref"]
REL = "research/math-fleet/workers/w35/official-forest-v2"
WORKFLOW = ".github/workflows/math-fleet-w35-official-forest-v2.yml"
SHARED = EVIDENCE / "research/math-fleet/workers/w35/hosted/verify.py"
if hashlib.sha256(SHARED.read_bytes()).hexdigest() != MANIFEST["shared_verify_sha256"]:
    raise ValueError("unexpected shared receipt parser")
spec = importlib.util.spec_from_file_location("w35_receipt", SHARED)
V = importlib.util.module_from_spec(spec)
spec.loader.exec_module(V)


def now():
    return datetime.now(timezone.utc).isoformat()


def detached(repo, expected):
    V.require(V.git(repo, "rev-parse", "HEAD") == expected, f"wrong commit for {repo.name}")
    V.require(subprocess.run(["git", "-C", str(repo), "symbolic-ref", "--quiet", "HEAD"],
                            capture_output=True).returncode == 1, f"{repo.name} is not detached")


def status():
    data = subprocess.check_output(["git", "status", "--porcelain=v1", "--untracked-files=all", "-z"], cwd=BASE)
    return [item.decode() for item in data.split(b"\0") if item]


def load_cache():
    return json.loads((HERE / "canonical-cache.json").read_bytes())["entries"]


def fixed_inputs():
    detached(BASE, MANIFEST["base"])
    detached(CANDIDATE, MANIFEST["candidate_commit"])
    detached(EVIDENCE, os.environ["GITHUB_SHA"])
    detached(FORMAL, MANIFEST["formal_commit"])
    V.require(os.environ["GITHUB_REF"] == BRANCH and os.environ["GITHUB_REPOSITORY"] == "tharunekam/math-work",
              "wrong execution repository or worker branch")
    V.require(V.git(CANDIDATE, "rev-parse", "HEAD:" + SOURCE) == PROOF["git_blob"], "wrong immutable source blob")
    V.require(V.file_record(V.safe_file(CANDIDATE, SOURCE), PROOF["path"]) == PROOF, "candidate bytes differ")
    V.require(not V.git(BASE, "ls-tree", "HEAD", "--", PROOF["path"]), "proof already exists at base")
    trusted = [V.canonical_record(BASE, path) for path in V.TRUSTED]
    for item in trusted:
        if item["path"] in MANIFEST["pinned_checker_tools"]:
            V.require(item["git_blob"] == MANIFEST["pinned_checker_tools"][item["path"]], "checker tool mismatch")
    V.require(V.read_json(BASE / "data/catalog.json")["meta"]["upstreamCommit"] == MANIFEST["formal_commit"]
              == V.FORMAL, "runtime pin differs")
    return trusted


def identity():
    return {"workflow_repository": os.environ["GITHUB_REPOSITORY"], "upstream_repository": "lefttosolve2/open-math-agents",
            "formal_repository": "google-deepmind/formal-conjectures",
            "github_workflow_commit": os.environ["GITHUB_SHA"], "candidate_commit": MANIFEST["candidate_commit"],
            "candidate_worker_ref": BRANCH, "upstream_ref": MANIFEST["intended_upstream_ref"],
            "upstream_commit": MANIFEST["base"], "checkout": "detached HEAD",
            "formal_commit": MANIFEST["formal_commit"], "run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "candidate": PROOF,
            "source_path_at_worker_commit": SOURCE, "official_argv":
                ["bash", "tools/check.sh", PROOF["path"], str(RESULTS / "verdict.json")],
            "official_cwd": str(BASE), "upstream_pr_submitted": False, "upstream_merged": False}


def preparation():
    record = dict(identity(), started_at=now(), official_checker_invoked=False, official_checked=False)
    try:
        V.require(status() == [], "upstream checker checkout must start clean")
        record["tree_status_before"] = []
        record["trusted"] = fixed_inputs()
        for path in ["run.py", "manifest.json", "canonical-cache.json", "primary-source-license.json",
                     "warmup.py", "canonical-cache.tar.gz"]:
            V.canonical_record(EVIDENCE, REL + "/" + path)
        V.canonical_record(EVIDENCE, WORKFLOW)
        V.require(V.read_json(RESULTS / "cache-warmup/cache-warmup.json")["status"] == "CACHE_WARMED",
                  "full canonical object cache unavailable")
        os.chdir(BASE)
        helper = runpy.run_path(str(BASE / "tools/proof_checkout.py"))
        required = helper["lint_prerequisites"](PROOF["path"])
        helper["restore"](required, "HEAD")
        restored = [V.canonical_record(BASE, path) for path in required if (BASE / path).is_file()]
        V.require(sorted(restored, key=lambda r: r["path"]) == sorted(load_cache(), key=lambda r: r["path"]),
                  "official restore did not produce exactly the nine pinned canonical ancestors")
        V.require(status() == [], "canonical restore changed the upstream tree")
        record.update(restored_ancestors=restored, restore="unchanged tools/proof_checkout.py: restore(lint_prerequisites(exact_path), HEAD)")
        dest = BASE / PROOF["path"]
        dest.parent.mkdir(exist_ok=True)
        shutil.copyfile(CANDIDATE / SOURCE, dest)
        V.require(V.file_record(dest, PROOF["path"]) == PROOF, "copy differs")
        record["tree_status_with_submission"] = status()
        V.require(record["tree_status_with_submission"] == ["?? " + PROOF["path"]], "unexpected submission tree")
        shutil.copyfile(dest, RESULTS / "candidate.lean")
        for item in ("manifest.json", "primary-source-license.json"):
            shutil.copyfile(HERE / item, RESULTS / item)
        shutil.copyfile(EVIDENCE / WORKFLOW, RESULTS / "workflow.yml")
        record["prepared"] = True
    except Exception as error:
        record.update(prepared=False, error=str(error))
        raise
    finally:
        record["finished_at"] = now()
        V.write_json(RESULTS / "preparation.json", record)


def official(env, record):
    args = record["official_argv"]
    with (RESULTS / "official.stdout.log").open("wb") as out, (RESULTS / "official.stderr.log").open("wb") as err:
        process = subprocess.Popen(args, cwd=BASE, env=env, stdout=out, stderr=err)
        record.update(official_checker_invoked=True, official_started_at=now())
        V.write_json(RESULTS / "result.json", record)
        start = time.monotonic()
        while True:
            try:
                code = process.wait(timeout=45)
                break
            except subprocess.TimeoutExpired:
                print(f"Official checker is running ({int(time.monotonic() - start)} seconds)", flush=True)
    record.update(official_checker_exit_code=code, official_finished_at=now(), seconds=round(time.monotonic()-start, 3))
    return code


def verification():
    record = dict(identity(), started_at=now(), official_checker_invoked=False, official_checked=False,
                  status="infrastructure_fault", official_checker_exit_code=None)
    try:
        prepared = V.read_json(RESULTS / "preparation.json")
        V.require(prepared.get("prepared") is True, "preparation was incomplete")
        V.require(status() == ["?? " + PROOF["path"]], "unexpected upstream tree before verification")
        V.require(fixed_inputs() == prepared["trusted"], "trusted checkout inputs changed")
        V.require(V.file_record(BASE / PROOF["path"], PROOF["path"]) == PROOF, "staged source changed")
        env = {k:v for k,v in os.environ.items() if not k.startswith(("OMA_", "LEAN_", "LAKE_", "GITHUB_", "GH_", "ACTIONS_", "GIT_"))
               and k not in {"BASH_ENV", "ENV", "PYTHONPATH", "PYTHONHOME", "SSH_ASKPASS"}}
        env.update(OMA_FC=str(FORMAL), OMA_CHECK_GIT_SOURCE="1")
        V.require(not V.git(FORMAL, "diff", "--name-only", "HEAD", "--"), "formal project starts modified")
        V.require(V.sha256((FORMAL / "lake-manifest.json").read_bytes()) == V.MANIFEST_SHA256, "wrong dependency manifest")
        V.require(V.invoke(["lake", "exe", "cache", "get"], FORMAL, RESULTS, "cache", env, 1200) == 0,
                  "dependency cache setup failed")
        runtime = V.runtime_snapshot(FORMAL)
        V.write_json(RESULTS / "runtime-before.json", runtime)
        for cmd, label in [(["lean", "--version"], "lean-version"), (["elan", "which", "lean"], "lean-location")]:
            V.require(V.invoke(cmd, FORMAL, RESULTS, label, env, 60) == 0, label + " failed")
        version = (RESULTS / "lean-version.stdout.log").read_text().strip()
        V.require("version 4.33.1," in version and V.COMPILER in version, "unexpected Lean version or commit")
        record.update(lean_version=version, lean_executable_sha256=V.sha256(Path((RESULTS / "lean-location.stdout.log").read_text().strip()).read_bytes()),
                      checker_environment={"OMA_FC":str(FORMAL), "OMA_CHECK_GIT_SOURCE":"1"}, runtime=runtime)
        rc = official(env, record)
        verdict = V.read_json(RESULTS / "verdict.json")
        record.update(official_verdict=verdict.get("verdict"), checker_returned_acceptance=(rc == 0 and verdict.get("verdict") == "accepted"),
                      reason=verdict.get("reason"),
                      verdict_sha256=V.sha256((RESULTS / "verdict.json").read_bytes()))
        print(json.dumps(verdict, ensure_ascii=False), flush=True)
        if verdict.get("verdict") in {"rejected", "fault"}:
            record["status"] = "checker_" + verdict["verdict"]
        V.require(fixed_inputs() == prepared["trusted"], "canonical checkout changed during checking")
        V.require(status() == ["?? " + PROOF["path"]], "unexpected checkout mutation")
        V.require(V.file_record(BASE / PROOF["path"], PROOF["path"]) == PROOF, "candidate changed")
        V.require(V.runtime_snapshot(FORMAL) == runtime, "dependency/toolchain changed")
        V.write_json(RESULTS / "runtime-after.json", runtime)
        V.archive_staged_modules(BASE, FORMAL, RESULTS)
        staged = V.read_json(RESULTS / "staged-canonical-inputs.json")
        V.require({item["path"] for item in staged} == {item["path"] for item in load_cache()}, "wrong staged closure")
        record["axioms"] = V.accepted_axioms(verdict, EXPECTED, rc)
        record.update(status="official_checked", official_checked=True)
    except Exception as error:
        record["error"] = str(error)
        raise
    finally:
        record["finished_at"] = now()
        V.write_json(RESULTS / "result.json", record)
        print(json.dumps(record, sort_keys=True), flush=True)


if __name__ == "__main__":
    RESULTS.mkdir(exist_ok=True)
    {"prepare": preparation, "check": verification}[sys.argv[1]]()
