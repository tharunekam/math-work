"""W865 adapter for the immutable, independently guarded W28 lemma checker."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

GUARD = Path("shared-guard/research/math-fleet/workers/w28/erdos50/verifier/verify.py").resolve()
GUARD_SHA256 = "6360c9506724afe873fe8221d47a7043f555e66216a7d8112d8fa3fdf7788077"
if hashlib.sha256(GUARD.read_bytes()).hexdigest() != GUARD_SHA256:
    raise ValueError("Shared Lean guard changed")
spec = importlib.util.spec_from_file_location("shared_lemma_guard", GUARD)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
driver.TARGET = "oeis-a392775"
driver.MODULE = "OMAStatements.S_oeis_a392775"
driver.WORKER_ROOT = "research/math-fleet/workers/w865"
driver.WORKER = driver.WORKER_ROOT + "/lean"
driver.REQUEST = driver.WORKER + "/request.json"
driver.UPSTREAM = "f30b72dbd83af17534d56b3c95361a1e9fbe3f60"
STATEMENT = "statements/oeis-a392775.lean"
STATEMENT_BLOB = "77e7938596768aaeee6097867e572fadfe822d9c"
MODULE_PATH = "OMAStatements/S_oeis_a392775.lean"


def prepare():
    sha = os.environ["GITHUB_SHA"]
    driver.require(os.environ["GITHUB_REF"] == "refs/heads/research/math-fleet/w865", "Wrong worker branch")
    driver.require(driver.git(driver.EVIDENCE, "rev-parse", "HEAD") == sha, "Wrong candidate checkout")
    driver.require(driver.git(driver.CHECKER, "rev-parse", "HEAD") == driver.UPSTREAM, "Wrong statement checkout")
    driver.require(driver.git(driver.FC, "rev-parse", "HEAD") == driver.FORMAL, "Wrong formal environment")
    driver.require((driver.FC / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
                   "Wrong Lean toolchain")
    manifest = (driver.FC / "lake-manifest.json").read_bytes()
    driver.require([p["rev"] for p in json.loads(manifest)["packages"] if p["name"] == "mathlib"] == [driver.MATHLIB],
                   "Wrong Mathlib revision")
    request_bytes, request_blob = driver.git_blob(driver.EVIDENCE, sha, driver.REQUEST, 4096)
    request = json.loads(request_bytes)
    fields = {"mode", "target", "source", "sha256", "goal", "goal_sha256", "declaration", "universe_count"}
    driver.require(set(request) == fields and request["mode"] == "lemma" and request["target"] == driver.TARGET,
                   "Wrong auxiliary request")
    driver.require(type(request["universe_count"]) is int and 0 <= request["universe_count"] <= 8,
                   "Invalid universe count")
    driver.require(re.fullmatch(r"MathFleet\.W865\.(?:[A-Za-z][A-Za-z0-9_]*\.)*[A-Za-z][A-Za-z0-9_]*",
                                request["declaration"]), "Invalid declaration")
    for key in ("source", "goal"):
        driver.require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]{0,96}\.lean", request[key]), "Invalid basename")
    for key in ("sha256", "goal_sha256"):
        driver.require(re.fullmatch(r"[a-f0-9]{64}", request[key]), "Invalid source digest")
    driver.require(request["source"] != request["goal"], "Expected proposition must be independent")
    source, source_info = driver.candidate(request["source"], request["sha256"], sha)
    goal, goal_info = driver.candidate(request["goal"], request["goal_sha256"], sha)
    statement, statement_blob = driver.git_blob(driver.CHECKER, driver.UPSTREAM, STATEMENT, 8192)
    driver.require(statement_blob == STATEMENT_BLOB, "Registered statement changed")
    target = driver.FC / MODULE_PATH
    target.parent.mkdir(parents=True, exist_ok=True)
    driver.require(not target.exists(), "Canonical module path already occupied")
    target.write_bytes(statement)
    # The immutable shared guard uses this name for its independent proposition.
    # The alias preserves the exact W865 proposition and is recorded separately.
    adapted_goal = goal + b"\nabbrev W28Expected : Prop := W865Expected\n"
    driver.INPUTS.mkdir()
    (driver.INPUTS / "W28Candidate.lean").write_bytes(source)
    (driver.INPUTS / "W28Goal.lean").write_bytes(adapted_goal)
    driver.record(
        status="prepared", started=driver.now(), mode="lemma", request=request,
        request_blob=request_blob, request_sha256=driver.digest(request_bytes),
        source=source_info,
        goal={"path": "inputs/W28Goal.lean", "sha256": driver.digest(adapted_goal),
              "bytes": len(adapted_goal), "original": goal_info, "alias": "W28Expected := W865Expected"},
        evidence_head=sha, run_id=os.environ["GITHUB_RUN_ID"], run_attempt=os.environ["GITHUB_RUN_ATTEMPT"],
        upstream=driver.UPSTREAM, formal=driver.FORMAL, mathlib=driver.MATHLIB,
        compiler=driver.COMPILER, compiler_archive_sha256=driver.ARCHIVE,
        manifest_sha256=driver.digest(manifest), target_file=MODULE_PATH,
        target_sha256=driver.digest(statement), target_git_blob=statement_blob,
        shared_guard_sha256=GUARD_SHA256, adapter_sha256=driver.digest(Path(__file__).read_bytes()),
        official_root_verdict=None)


def main():
    operation = sys.argv[1]
    try:
        {"prepare": prepare, "preflight": driver.preflight, "check": driver.check}[operation]()
    except Exception as exc:
        driver.record(status="verification_failed", operation=operation, error=str(exc), finished=driver.now(),
                      official_root_verdict=None)
        raise
    finally:
        if driver.RECEIPT.exists():
            print("W865_RECEIPT_BEGIN", flush=True)
            print(driver.RECEIPT.read_text(), end="", flush=True)
            print("W865_RECEIPT_END", flush=True)
        if operation == "check":
            for name in ("standalone_source.log", "expected_type.log", "lemma_audit.log"):
                path = driver.RESULTS / name
                if path.exists():
                    print("W865_LOG_BEGIN " + name, flush=True)
                    print(path.read_text(), end="", flush=True)
                    print("W865_LOG_END " + name, flush=True)


if __name__ == "__main__":
    main()
