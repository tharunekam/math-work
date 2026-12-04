#!/usr/bin/env python3
"""Check a new reduction, then its exact dependent proof, with original OMA tools.

The new prerequisite remains explicitly noncanonical until publication. Acceptance
of either file is recorded separately; no acceptance implies the root is solved.
"""
import argparse
import fcntl
import os
from pathlib import Path
import re
import shutil
import sys

from receipt_core import (
    COMMIT, SHA256, SOURCE_PATH, TRUSTED_PATHS, accepted_axioms, checked_file,
    digest, git, inspect_lint, invoke, read_json, require, runtime_snapshot,
    safe_relative, source_module, write_json,
)

REDUCTION = "reductions/oeis-a261176.R1.H2.R1.lean"
PROOF = "proofs/oeis-a261176.R1.H2.R1.H2.lean"
CANONICAL = {"statements/oeis-a261176.lean", "reductions/oeis-a261176.R1.lean"}


def validate_pair(request):
    require(request.get("schema_version") == 3, "unsupported pair request schema")
    require(request.get("mode") == "checked_reduction_then_dependent_proof", "wrong pair mode")
    require(request["checker_repository"] == "lefttosolve2/open-math-agents", "wrong checker repository")
    require(request["formal_repository"] == "google-deepmind/formal-conjectures", "wrong runtime repository")
    for key in ("checker_commit", "formal_commit"):
        require(COMMIT.fullmatch(request[key]) is not None, "nonimmutable " + key)
    trusted = request["trusted_checker_files"]
    require(len(trusted) == len(TRUSTED_PATHS) and {r["path"] for r in trusted} == TRUSTED_PATHS,
            "incomplete official checker and policy inventory")
    for row in trusted:
        require(COMMIT.fullmatch(row["git_blob"]) is not None, "invalid policy blob")
    checks = request["checks"]
    require(len(checks) == 2, "pair needs exactly two ordered checks")
    require([c["role"] for c in checks] == ["new_reduction", "dependent_proof"], "wrong check order")
    require([c["expected_lint"]["file"] for c in checks] == [REDUCTION, PROOF], "unexpected pair files")
    require(checks[0]["expected_lint"]["type"] == "reduction", "first check is not a reduction")
    require(checks[1]["expected_lint"]["type"] == "step", "second check is not a step proof")
    require(checks[1]["expected_lint"]["prerequisite"] == REDUCTION, "child does not use checked reduction")
    require(checks[0]["expected_lint"]["prerequisite"] in CANONICAL, "reduction ancestor is not canonical")
    require(len(checks[0]["expected_lint"].get("hypotheses", [])) == 2, "reduction hypotheses changed")
    inputs = request["inputs"]
    require(len(inputs) == 4 and {r["path"] for r in inputs} == CANONICAL | {REDUCTION, PROOF},
            "unexpected input inventory")
    require(len({r["input_path"] for r in inputs}) == len(inputs), "duplicate archive path")
    for row in inputs:
        require(SOURCE_PATH.fullmatch(row["path"]) is not None, "invalid source path")
        safe_relative(row["input_path"])
        require(SHA256.fullmatch(row["sha256"]) is not None, "invalid source digest")
        if row["path"] in CANONICAL:
            require(row["origin"] == "canonical" and row["canonical_blob_at_pin"] == row["git_blob"],
                    "noncanonical ancestor")
        else:
            role = "candidate_reduction" if row["path"] == REDUCTION else "candidate_proof"
            require(row["origin"] == role and row["canonical_blob_at_pin"] is None,
                    "new candidate incorrectly represented as canonical")
    for check in checks:
        expected = check["expected_lint"]
        require(expected["problem"] == Path(expected["file"]).stem, "target path mismatch")
        require(check["source_sha256"] == next(r["sha256"] for r in inputs if r["path"] == expected["file"]),
                "check source digest mismatch")
        inspect_lint(expected, expected)
    safe_relative(request["packet_path"])
    require(re.fullmatch(r"[A-Za-z0-9_./-]+", request["packet_path"]), "invalid packet path")
    require(request["workflow_path"] == ".github/workflows/w11-delacorte-check.yml", "wrong workflow")
    require(request["scope"]["full_root_solved"] is False, "cannot assert full root closure")
    require(request["scope"]["original_H2_solved"] is False, "cannot assert original H2 closure")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    outcome = {"schema_version": 3, "status": "infrastructure_fault", "official_checked": False,
               "upstream_merged": False, "publication_status": "awaiting_prerequisite",
               "full_root_solved": False, "original_H2_solved": False, "checks": [],
               "github_sha": os.environ.get("GITHUB_SHA"), "github_run_id": os.environ.get("GITHUB_RUN_ID"),
               "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}
    active = None
    try:
        base = evidence / safe_relative(args.packet)
        require(base.resolve().is_relative_to(evidence), "packet escapes evidence checkout")
        request = read_json(base / "request.json")
        validate_pair(request)
        require(request["packet_path"] == args.packet, "unexpected packet location")
        outcome.update(checker_commit=request["checker_commit"], formal_commit=request["formal_commit"],
                       scope=request["scope"])
        evidence_head = git(evidence, "rev-parse", "HEAD")
        if os.environ.get("GITHUB_SHA"):
            require(evidence_head == os.environ["GITHUB_SHA"], "evidence differs from workflow commit")
        outcome["evidence_commit"] = evidence_head
        require(git(checker, "rev-parse", "HEAD") == request["checker_commit"], "wrong checker commit")
        for name in ("request.json", "verify.py", "receipt_core.py"):
            shutil.copyfile(base / name, results / name)
        shutil.copyfile(evidence / request["workflow_path"], results / "workflow.yml")
        require(not git(formal, "diff", "--name-only", "HEAD", "--"), "runtime starts modified")
        require(digest((base / "inputs/runtime/elan-init.sh").read_bytes()) == request["runtime"]["elan_installer_sha256"],
                "archived installer differs")
        for row in request["trusted_checker_files"]:
            require(git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"], "noncanonical policy blob")
        before = [checked_file(checker, r["path"], r) for r in request["trusted_checker_files"]]
        write_json(results / "checker-before.json", before)
        canonical_paths = git(checker, "ls-tree", "-r", "--name-only", "HEAD", "--", "reductions", "statements").splitlines()
        module_sources = {}
        for path in canonical_paths:
            if path.endswith(".lean"):
                module_sources.setdefault(source_module(path), []).append(path)
        require(source_module(REDUCTION) not in module_sources, "new reduction module collides with canonical source")
        input_before = []
        for row in request["inputs"]:
            input_before.append(checked_file(base, row["input_path"], row))
            archive = results / row["input_path"]
            archive.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / row["input_path"], archive)
            existing = git(checker, "ls-tree", "HEAD", "--", row["path"])
            actual_blob = existing.split()[2] if existing else None
            require(actual_blob == row["canonical_blob_at_pin"], "canonical input inventory changed")
            if row["origin"] == "canonical":
                require(module_sources.get(source_module(row["path"])) == [row["path"]], "ambiguous canonical module")
            destination = checker / row["path"]
            if destination.exists():
                checked_file(checker, row["path"], row)
            else:
                destination.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(base / row["input_path"], destination)
        write_json(results / "inputs-before.json", input_before)
        require(read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"] == request["formal_commit"],
                "catalog requires a different runtime")
        env = {k: v for k, v in os.environ.items()
               if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_")) and k not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env["OMA_FC"] = str(formal)
        write_json(results / "checker-environment.json", {"OMA_FC": str(formal), "other_OMA_variables": [],
                   "runner_os": sys.platform, "python_version": sys.version,
                   "environment_value_hashes": {k: digest(v.encode()) for k, v in sorted(env.items())}})
        with (formal / "runtime.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            require(git(formal, "rev-parse", "HEAD") == request["formal_commit"], "wrong runtime checkout")
            require(digest((formal / "lake-manifest.json").read_bytes()) == request["runtime"]["lake_manifest_sha256"],
                    "dependency lock differs before cache setup")
            require(invoke(["lake", "exe", "cache", "get"], formal, results, "cache", env, 1200) == 0,
                    "pinned cache setup failed")
            runtime_before = runtime_snapshot(formal, request)
            write_json(results / "runtime-before.json", runtime_before)
            require(invoke(["lean", "--version"], formal, results, "lean-version", env, 60) == 0, "Lean version failed")
            version = (results / "lean-version.stdout.log").read_text()
            toolchain_version = request["runtime"]["lean_toolchain"].rsplit(":v", 1)[-1]
            require("version " + toolchain_version in version and request["runtime"]["lean_compiler_commit"][:8] in version,
                    "unexpected compiler identity")
            require(invoke(["elan", "which", "lean"], formal, results, "lean-location", env, 60) == 0,
                    "compiler location failed")
            compiler = Path((results / "lean-location.stdout.log").read_text().strip())
            write_json(results / "compiler.json", {"path": str(compiler), "sha256": digest(compiler.read_bytes()),
                                                   "version": version.strip()})
            for index, check in enumerate(request["checks"]):
                receipt = results / check["role"]
                receipt.mkdir()
                expected = check["expected_lint"]
                active = {"role": check["role"], "file": expected["file"], "target_id": expected["problem"],
                          "source_sha256": check["source_sha256"], "official_checked": False,
                          "status": "infrastructure_fault", "upstream_merged": False,
                          "canonical_at_checker_pin": False}
                outcome["checks"].append(active)
                if index:
                    require(outcome["checks"][0]["official_checked"] is True, "new reduction was not accepted")
                    reduction = next(r for r in request["inputs"] if r["path"] == REDUCTION)
                    checked_file(base, reduction["input_path"], reduction)
                    checked_file(checker, REDUCTION, reduction)
                    active["publication_prerequisite"] = REDUCTION
                    active["prerequisite_source_sha256"] = reduction["sha256"]
                    active["prerequisite_verdict_sha256"] = outcome["checks"][0]["verdict_sha256"]
                    active["publication_status"] = "awaiting_prerequisite"
                require(invoke(["python3", "-I", "tools/lint.py", expected["file"], "data/catalog.json"],
                               checker, receipt, "lint", env, 90) == 0, "official lint rejected " + expected["file"])
                inspect_lint(read_json(receipt / "lint.stdout.log"), expected)
                rc = invoke(["bash", "tools/check.sh", expected["file"], str(receipt / "verdict.json")],
                            checker, receipt, "official-check", env, 3150)
                active["official_checker_exit_code"] = rc
                verdict = read_json(receipt / "verdict.json")
                active["official_verdict"] = verdict.get("verdict")
                active["status"] = {"rejected": "checker_rejected", "fault": "checker_fault"}.get(
                    verdict.get("verdict"), "infrastructure_fault")
                after = [checked_file(checker, r["path"], r) for r in request["trusted_checker_files"]]
                require(before == after, "trusted checker inputs changed")
                write_json(receipt / "checker-after.json", after)
                staged = []
                for row in request["inputs"]:
                    checked_file(base, row["input_path"], row)
                    staged.append(checked_file(checker, row["path"], row))
                    if row["origin"] == "canonical" or (index and row["path"] == REDUCTION):
                        checked_file(formal, source_module(row["path"]), row)
                write_json(receipt / "staged-inputs-after.json", staged)
                runtime_after = runtime_snapshot(formal, request)
                require(runtime_before == runtime_after, "runtime identities changed")
                write_json(receipt / "runtime-after.json", runtime_after)
                (receipt / "official-lakefile.diff").write_text(git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
                active["axioms"] = accepted_axioms(verdict, expected, rc)
                active["verdict_sha256"] = digest((receipt / "verdict.json").read_bytes())
                active.update(status="official_checked", official_checked=True)
                write_json(receipt / "result.json", active)
                write_json(results / "result.json", outcome)
            outcome.update(status="official_checked", official_checked=True)
    except Exception as error:
        outcome["error"] = str(error)
        if active is not None:
            active["error"] = str(error)
            write_json(results / active["role"] / "result.json", active)
            outcome["status"] = active["status"]
    finally:
        write_json(results / "result.json", outcome)
        sums = [digest(p.read_bytes()) + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(sums) + "\n")
        print(__import__("json").dumps(outcome, sort_keys=True))
    return 0 if outcome["official_checked"] else 1


if __name__ == "__main__":
    sys.exit(main())
