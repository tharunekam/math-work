#!/usr/bin/env python3
"""Run four fixed recovered reductions through the unchanged official checker."""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import sys


RUN = Path("research/math-fleet/workers/w10/runs/20261203-publication-recovery")
BASE = RUN / "prerequisite-check"
SOURCE = RUN / "pending-proof-check"
SOURCE_REQUEST_SHA256 = "0e07c2ae44e109cf3076dfc71ba915c6a95aea79067696a5563db4f1f60606a7"
HELPER_SHA256 = "94591ce6999db7cf7f6a67bece653ef7a24b9d40950174b7ddc65432c49fe7b9"


def load_helper(evidence):
    path = evidence / SOURCE / "verify.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != HELPER_SHA256:
        raise ValueError("reviewed helper bytes changed")
    spec = importlib.util.spec_from_file_location("reviewed_leaf_verifier", path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    return helper


def expected_lint(reduction_id):
    target_id = reduction_id.rsplit(".", 1)[0]
    ancestor, hypothesis = target_id.rsplit(".", 1)
    module = lambda name: "R_" + re.sub(r"[^A-Za-z0-9]", "_", name)
    return {"file": "reductions/" + reduction_id + ".lean", "type": "reduction",
            "problem": reduction_id, "theorem": "OMA." + module(reduction_id) + ".main",
            "target": "OMA." + module(ancestor) + "." + hypothesis,
            "imports": "OMAReductions." + module(ancestor),
            "prerequisite": "reductions/" + ancestor + ".lean"}


def validate_request(helper, request, source_request):
    helper.validate_request(source_request)
    targets = [{"file": "reductions/" + key + ".lean", "sha256": value,
                "expected_lint": expected_lint(key)}
               for key, value in helper.ARCHIVED_REDUCTIONS.items()]
    helper.require(request["targets"] == targets, "request must name the four fixed reductions in dependency order")
    helper.require(request["checker_commit"] == helper.CHECKER_COMMIT and
                   request["formal_commit"] == helper.FORMAL_COMMIT, "checker/runtime pin changed")
    helper.require(request["source_request_sha256"] == SOURCE_REQUEST_SHA256 and
                   request["helper_sha256"] == HELPER_SHA256, "reviewed source binding changed")
    return targets


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in
                                         (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    outcome = {"schema_version": 1, "scope": "four fixed prerequisite reductions only",
               "status": "infrastructure_fault", "canonical_merged": False,
               "leaf_rechecked": False, "github_sha": os.environ.get("GITHUB_SHA"),
               "github_run_id": os.environ.get("GITHUB_RUN_ID"), "checks": []}
    helper = None
    try:
        helper = load_helper(evidence)
        base, source = evidence / BASE, evidence / SOURCE
        helper.checked_file(source, "request.json", {"sha256": SOURCE_REQUEST_SHA256})
        request = helper.read_json(base / "request.json")
        source_request = helper.read_json(source / "request.json")
        targets = validate_request(helper, request, source_request)
        for row in targets:
            outcome["checks"].append({"file": row["file"], "sha256": row["sha256"], "status": "not_run"})
        for src, dest in ((base / "request.json", "request.json"), (base / "verify.py", "verify.py"),
                          (source / "request.json", "source-request.json"),
                          (source / "verify.py", "reviewed-helper.py"),
                          (evidence / ".github/workflows/w10-prerequisite-check.yml", "workflow.yml")):
            shutil.copyfile(src, results / dest)
        helper.checked_file(base, "current-base-equivalence.json", request["current_base_equivalence"])
        shutil.copyfile(base / "current-base-equivalence.json", results / "current-base-equivalence.json")
        helper.require(helper.git(checker, "rev-parse", "HEAD") == helper.CHECKER_COMMIT,
                       "wrong official checker checkout")
        for row in source_request["trusted_checker_files"]:
            helper.require(helper.git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                           "trusted input is not from the pinned commit")
        before = [helper.checked_file(checker, row["path"], row)
                  for row in source_request["trusted_checker_files"]]
        helper.write_json(results / "checker-before.json", before)
        inputs = []
        for row in source_request["inputs"]:
            inputs.append(helper.checked_file(source, row["input_path"], row))
            archive = results / row["input_path"]
            archive.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / row["input_path"], archive)
            existing = helper.git(checker, "ls-tree", "HEAD", "--", row["path"])
            actual_blob = existing.split()[2] if existing else None
            helper.require(actual_blob == row["canonical_blob_at_pin"], "canonical source inventory changed")
            destination = checker / row["path"]
            if destination.exists():
                helper.checked_file(checker, row["path"], row)
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source / row["input_path"], destination)
        helper.write_json(results / "inputs-before.json", inputs)
        helper.require(helper.read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] ==
                       helper.FORMAL_COMMIT, "catalog runtime pin changed")
        env = {key: value for key, value in os.environ.items() if not key.startswith("OMA_")}
        env["OMA_FC"] = str(formal)
        helper.write_json(results / "checker-environment.json", {"OMA_FC": str(formal), "other_OMA_variables": []})
        with (formal / ".w10-check.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            helper.require(helper.git(formal, "rev-parse", "HEAD") == helper.FORMAL_COMMIT,
                           "wrong Formal Conjectures checkout")
            helper.require(helper.digest((formal / "lake-manifest.json").read_bytes()) ==
                           source_request["runtime"]["lake_manifest_sha256"], "dependency manifest changed")
            helper.require(helper.invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 900) == 0,
                           "pinned dependency/cache setup failed")
            runtime_before = helper.runtime_snapshot(formal, source_request)
            helper.write_json(results / "runtime-before.json", runtime_before)
            helper.require(helper.invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0,
                           "Lean version failed")
            version = (results / "lean-version.stdout.log").read_text()
            helper.require("version 4.33.1" in version and "819816b2" in version, "Lean compiler changed")
            for index, row in enumerate(targets):
                entry = outcome["checks"][index]
                entry["status"] = "infrastructure_fault"
                checkdir = results / ("check-" + str(index + 1).zfill(2))
                checkdir.mkdir()
                expected = row["expected_lint"]
                lint_rc = helper.invoke(["python3", "-I", "tools/lint.py", row["file"], "data/catalog.json"],
                                        checker, checkdir, "lint", env, 60)
                helper.require(lint_rc == 0, "official lint rejected " + row["file"])
                helper.inspect_lint(helper.read_json(checkdir / "lint.stdout.log"), expected)
                rc = helper.invoke(["bash", "tools/check.sh", row["file"], str(checkdir / "verdict.json")],
                                   checker, checkdir, "official-check", env, 3150)
                after = [helper.checked_file(checker, item["path"], item)
                         for item in source_request["trusted_checker_files"]]
                helper.require(before == after, "trusted checker bytes changed")
                helper.write_json(checkdir / "checker-after.json", after)
                staged = []
                imported = set(helper.CANONICAL_REDUCTIONS) | set(list(helper.ARCHIVED_REDUCTIONS)[:index])
                for item in source_request["inputs"]:
                    helper.checked_file(source, item["input_path"], item)
                    staged.append(helper.checked_file(checker, item["path"], item))
                    stem = Path(item["path"]).stem
                    if stem in imported:
                        module = "OMAReductions/R_" + re.sub(r"[^A-Za-z0-9]", "_", stem) + ".lean"
                        helper.checked_file(formal, module, item)
                helper.write_json(checkdir / "staged-inputs-after.json", staged)
                runtime_after = helper.runtime_snapshot(formal, source_request)
                helper.require(runtime_before == runtime_after, "runtime dependency identities changed")
                helper.write_json(checkdir / "runtime-after.json", runtime_after)
                verdict = helper.read_json(checkdir / "verdict.json")
                entry.update({"official_verdict": verdict.get("verdict"), "official_checker_exit_code": rc,
                              "verdict_path": str((checkdir / "verdict.json").relative_to(results)),
                              "verdict_sha256": helper.digest((checkdir / "verdict.json").read_bytes())})
                entry["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(
                    verdict.get("verdict"), "infrastructure_fault")
                outcome["status"] = entry["status"]
                entry["axioms"] = helper.accepted_axioms(verdict, expected, rc)
                entry["status"] = "accepted_independent_check"
            outcome["status"] = "four_reductions_accepted"
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        (results / "result.json").write_text(json.dumps(outcome, indent=2, sort_keys=True) + "\n")
        (results / "SHA256SUMS").write_text("".join(
            hashlib.sha256(path.read_bytes()).hexdigest() + "  " + path.relative_to(results).as_posix() + "\n"
            for path in sorted(results.rglob("*")) if path.is_file() and path.name != "SHA256SUMS"))
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["status"] == "four_reductions_accepted" else 1


if __name__ == "__main__":
    sys.exit(main())
