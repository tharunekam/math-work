#!/usr/bin/env python3
"""Recheck one existing canonical proof solely as a runtime smoke test."""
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

DRIVER_BLOB = "19033486cf2d715770470fe9f608583333422ede"
TARGET = "oeis-a141849"
WORKFLOW = ".github/workflows/math-fleet-w23-check.yml"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "checker", "formal", "results"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    evidence, checker, formal, results = [
        p.resolve() for p in (args.evidence, args.checker, args.formal, args.results)]
    results.mkdir(parents=True, exist_ok=False)
    outcome = {
        "schema_version": 1,
        "scope": "existing_canonical_proof_infrastructure_smoke",
        "status": "infrastructure_fault",
        "infrastructure_smoke_passed": False,
        "new_mathematical_result": False,
        "claim_created": False,
        "upstream_changed": False,
        "github_sha": os.environ.get("GITHUB_SHA"),
        "github_run_id": os.environ.get("GITHUB_RUN_ID"),
        "github_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
    }
    try:
        relative = Path(args.packet)
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError("unsafe packet path")
        base = evidence / relative
        if not base.resolve().is_relative_to(evidence):
            raise ValueError("packet escapes evidence")
        raw = (base / "verify.py").read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        if blob != DRIVER_BLOB:
            raise ValueError("pinned verification helper changed")
        sys.dont_write_bytecode = True
        spec = importlib.util.spec_from_file_location("pinned_official_verifier", base / "verify.py")
        v = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(v)
        require = v.require
        request = v.read_json(base / "request.json")
        require(request.get("schema_version") == 2, "wrong manifest schema")
        require(request.get("purpose") == "infrastructure_smoke", "not a smoke manifest")
        require(request.get("mode") == "canonical_smoke", "not canonical smoke mode")
        require(request.get("target_id") == TARGET, "unreviewed smoke target")
        require(request.get("packet_path") == args.packet, "packet mismatch")
        require(request.get("workflow_path") == WORKFLOW, "workflow mismatch")
        require(request.get("checker_repository") == "lefttosolve2/open-math-agents",
                "wrong canonical checker repository")
        require(request.get("formal_repository") == "google-deepmind/formal-conjectures",
                "wrong Formal Conjectures repository")
        require(request.get("publication") == {
            "new_claim": False, "new_pull_request": False, "publish_proof": False},
            "smoke manifest must forbid mathematical publication")
        for key in ("checker_commit", "formal_commit"):
            require(v.COMMIT.fullmatch(request[key]) is not None, "nonimmutable " + key)
        expected = request["expected_lint"]
        proof_path = "proofs/" + TARGET + ".lean"
        statement_path = "statements/" + TARGET + ".lean"
        require(expected["file"] == proof_path and expected["problem"] == TARGET
                and expected["type"] == "proof" and expected["theorem"] == "OMA.solution"
                and expected["target"] == "type_of% @OMA.S_oeis_a141849.main"
                and expected["imports"] == "OMAStatements.S_oeis_a141849"
                and expected["prerequisite"] == statement_path, "smoke target identity changed")
        require(not any(key in expected for key in ("skipAxiomsOf", "placeholders", "hypotheses")),
                "smoke target cannot skip obligations")
        inputs = request["inputs"]
        require(len(inputs) == 2 and {r["path"] for r in inputs} == {proof_path, statement_path},
                "smoke input inventory changed")
        require(len({r["input_path"] for r in inputs}) == 2, "duplicate archive path")
        for row in inputs:
            require(row["origin"] == "canonical"
                    and row["git_blob"] == row["canonical_blob_at_pin"],
                    "smoke inputs must be existing canonical bytes")
            require(v.COMMIT.fullmatch(row["git_blob"]) is not None
                    and v.SHA256.fullmatch(row["sha256"]) is not None, "bad source hash")
        proof_row = next(row for row in inputs if row["path"] == proof_path)
        require(proof_row["sha256"] == request["proof_sha256"], "proof SHA-256 disagrees")
        trusted = request["trusted_checker_files"]
        require(len(trusted) == len(v.TRUSTED_PATHS)
                and {r["path"] for r in trusted} == v.TRUSTED_PATHS, "incomplete checker inventory")
        require(v.git(evidence, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"],
                "evidence differs from triggering commit")
        require(v.git(checker, "rev-parse", "HEAD") == request["checker_commit"],
                "wrong canonical checker commit")
        require(v.git(formal, "rev-parse", "HEAD") == request["formal_commit"],
                "wrong formal commit")
        require(not v.git(checker, "diff", "--name-only", "HEAD", "--"),
                "canonical checkout starts modified")
        require(not v.git(formal, "diff", "--name-only", "HEAD", "--"),
                "formal checkout starts modified")
        require(v.digest((base / "inputs/runtime/elan-init.sh").read_bytes())
                == request["runtime"]["elan_installer_sha256"], "installer hash mismatch")
        for name in ("request.json", "verify.py", "smoke.py"):
            shutil.copyfile(base / name, results / name)
        shutil.copyfile(evidence / WORKFLOW, results / "workflow.yml")
        for row in trusted:
            require(v.git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                    "checker policy not from pinned commit: " + row["path"])
        before = [v.checked_file(checker, r["path"], r) for r in trusted]
        v.write_json(results / "checker-before.json", before)
        source_before = []
        for row in inputs:
            source_before.append(v.checked_file(base, row["input_path"], row))
            require(v.git(checker, "rev-parse", "HEAD:" + row["path"]) == row["git_blob"],
                    "source is not existing canonical proof/prerequisite")
            v.checked_file(checker, row["path"], row)
            archive = results / v.safe_relative(row["input_path"])
            archive.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(base / row["input_path"], archive)
        v.write_json(results / "inputs-before.json", source_before)
        canonical_paths = v.git(checker, "ls-tree", "-r", "--name-only", "HEAD", "--",
                                "reductions", "statements").splitlines()
        module = v.source_module(statement_path)
        require([p for p in canonical_paths if p.endswith(".lean")
                 and v.source_module(p) == module] == [statement_path],
                "ambiguous canonical statement module")
        require(v.read_json(checker / "data/catalog.json")["meta"]["upstreamCommit"]
                == request["formal_commit"], "catalog requires another runtime")
        outcome.update(target_id=TARGET, proof_sha256=request["proof_sha256"],
                       checker_commit=request["checker_commit"],
                       formal_commit=request["formal_commit"], driver_git_blob=blob)
        env = {key: value for key, value in os.environ.items()
               if not key.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))
               and key not in {"GIT_ASKPASS", "SSH_ASKPASS"}}
        env["OMA_FC"] = str(formal)
        v.write_json(results / "checker-environment.json",
                     {"OMA_FC": str(formal), "other_OMA_variables": [],
                      "runner_os": sys.platform, "python_version": sys.version})
        lint_rc = v.invoke(["python3", "-I", "tools/lint.py", proof_path, "data/catalog.json"],
                           checker, results, "lint", env, 90)
        require(lint_rc == 0, "official lint rejected canonical source")
        v.inspect_lint(v.read_json(results / "lint.stdout.log"), expected)
        with (formal / "runtime.lock").open("w") as lock:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            require(v.digest((formal / "lake-manifest.json").read_bytes())
                    == request["runtime"]["lake_manifest_sha256"], "dependency lock mismatch")
            require(v.invoke(["lake", "exe", "cache", "get"], formal, results,
                             "cache", env, 1200) == 0, "pinned cache acquisition failed")
            runtime_before = v.runtime_snapshot(formal, request)
            v.write_json(results / "runtime-before.json", runtime_before)
            require(v.invoke(["lean", "--version"], formal, results,
                             "lean-version", env, 60) == 0, "Lean version failed")
            version = (results / "lean-version.stdout.log").read_text()
            toolchain_version = request["runtime"]["lean_toolchain"].rsplit(":v", 1)[-1]
            require("version " + toolchain_version in version
                    and request["runtime"]["lean_compiler_commit"][:8] in version,
                    "wrong Lean compiler identity")
            require(v.invoke(["elan", "which", "lean"], formal, results,
                             "lean-location", env, 60) == 0, "compiler location failed")
            compiler = Path((results / "lean-location.stdout.log").read_text().strip())
            v.write_json(results / "compiler.json",
                         {"path": str(compiler), "sha256": v.digest(compiler.read_bytes()),
                          "version": version.strip()})
            rc = v.invoke(["bash", "tools/check.sh", proof_path, str(results / "verdict.json")],
                          checker, results, "official-check", env, 600)
            outcome["official_checker_exit_code"] = rc
            verdict = v.read_json(results / "verdict.json")
            outcome["official_verdict"] = verdict.get("verdict")
            after = [v.checked_file(checker, r["path"], r) for r in trusted]
            require(before == after, "official checker inputs changed")
            v.write_json(results / "checker-after.json", after)
            for row in inputs:
                v.checked_file(base, row["input_path"], row)
                v.checked_file(checker, row["path"], row)
                if row["path"] == statement_path:
                    v.checked_file(formal, module, row)
            require(not v.git(checker, "diff", "--name-only", "HEAD", "--"),
                    "canonical checkout changed")
            runtime_after = v.runtime_snapshot(formal, request)
            require(runtime_before == runtime_after, "runtime dependency identities changed")
            v.write_json(results / "runtime-after.json", runtime_after)
            (results / "official-lakefile.diff").write_text(
                v.git(formal, "diff", "HEAD", "--", "lakefile.toml") + "\n")
            outcome["axioms"] = v.accepted_axioms(verdict, expected, rc)
            outcome["verdict_sha256"] = v.digest((results / "verdict.json").read_bytes())
            outcome["status"] = "canonical_smoke_passed"
            outcome["infrastructure_smoke_passed"] = True
    except Exception as error:
        outcome["error"] = str(error)
    finally:
        (results / "result.json").write_text(json.dumps(outcome, indent=2, sort_keys=True) + "\n")
        rows = [hashlib.sha256(p.read_bytes()).hexdigest() + "  " + p.relative_to(results).as_posix()
                for p in sorted(results.rglob("*")) if p.is_file() and p.name != "SHA256SUMS"]
        (results / "SHA256SUMS").write_text("\n".join(rows) + "\n")
        print(json.dumps(outcome, sort_keys=True))
    return 0 if outcome["infrastructure_smoke_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
