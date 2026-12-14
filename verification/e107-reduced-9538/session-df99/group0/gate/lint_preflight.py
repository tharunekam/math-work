#!/usr/bin/env python3
"""Replay the unmodified pinned linter on all six exact Group0 gate sources.

This is only static preflight. It neither runs Lean nor records stock acceptance.
All writes stay beneath this inert preparation's preflight directory.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-repo", type=Path, required=True)
    parser.add_argument("--upstream-repo", type=Path, required=True)
    parser.add_argument("--output-name", required=True)
    args = parser.parse_args()
    assert Path(args.output_name).name == args.output_name
    stage = HERE / "preflight" / args.output_name
    assert not stage.exists(), "Use a fresh preflight output name"
    stage.mkdir(parents=True)
    request_bytes = (HERE / "request.json").read_bytes()
    request = json.loads(request_bytes)
    source_commit = request["provenance"]["source_commit"]
    upstream_commit = request["upstream"]["commit"]
    trusted = {row["path"]: row for row in request["upstream"]["trusted_files"]}
    report = {"schema": "e107-group0-current-lint-preflight-v1",
              "session": request["session"], "status": "running",
              "source_commit": source_commit, "upstream_commit": upstream_commit,
              "request_identity": identity(request_bytes), "trusted_inputs": [],
              "stages": [], "lean_executed": False,
              "canonical_stock_acceptance_claimed": False,
              "workflow_activated": False, "group0_proved": False}

    def save():
        (stage / "audit.json").write_text(json.dumps(report, indent=2)+"\n")

    def write_pinned(path, raw, row):
        actual = identity(raw)
        assert actual == {key: row[key] for key in actual}, path
        target = stage / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(raw)
        return {"path": path, **actual}

    try:
        for path in ("tools/lint.py", "tools/large_proofs.txt", "data/catalog.json",
                     "data/extra.json", "data/extra2.json", "data/extra3.json.gz",
                     "data/placeholders.json"):
            raw = git(args.upstream_repo, "show", upstream_commit+":"+path)
            report["trusted_inputs"].append(write_pinned(path, raw, trusted[path]))
        for row in request["canonical"]:
            actual_blob = git(args.upstream_repo, "rev-parse", upstream_commit+":"+row["path"]).decode().strip()
            assert actual_blob == row["git_blob"], row["path"]
            cached = HERE / "baseline/canonical" / (actual_blob+".lean")
            raw = cached.read_bytes() if cached.exists() else git(args.upstream_repo, "show", upstream_commit+":"+row["path"])
            report["trusted_inputs"].append(write_pinned(row["path"], raw, row))
        for row in request["stages"]:
            raw = git(args.source_repo, "show", source_commit+":"+row["source_path"])
            source_identity = write_pinned(row["path"], raw, row)
            argv = ["python3", "-I", "tools/lint.py", row["path"], "data/catalog.json"]
            started = time.monotonic()
            result = subprocess.run(argv, cwd=stage, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, timeout=150)
            stdout_name, stderr_name = row["id"]+".stdout", row["id"]+".stderr"
            (stage/stdout_name).write_bytes(result.stdout)
            (stage/stderr_name).write_bytes(result.stderr)
            record = {"id": row["id"], "source_path": row["source_path"],
                      "source": source_identity, "argv": argv, "cwd": str(stage),
                      "exit_code": result.returncode,
                      "elapsed_seconds": round(time.monotonic()-started, 6),
                      "stdout": stdout_name, "stderr": stderr_name,
                      "stdout_identity": identity(result.stdout),
                      "stderr_identity": identity(result.stderr)}
            report["stages"].append(record)
            record["verdict"] = verdict = json.loads(result.stdout)
            record["expected_fields_match"] = all(
                verdict.get(key) == row["expected"][key]
                for key in ("type", "problem", "theorem", "imports", "target"))
            if row["hypothesis_count"]:
                record["expected_fields_match"] &= (
                    len(verdict.get("hypotheses", [])) == row["hypothesis_count"]
                    and verdict.get("module") == row["module"])
            record["passed"] = (result.returncode == 0 and verdict.get("ok") is True
                                and verdict.get("errors") == []
                                and record["expected_fields_match"])
            save()
            print(json.dumps({"stage": row["id"], "exit_code": result.returncode,
                              "passed": record["passed"], "errors": verdict.get("errors")}), flush=True)
        report["trusted_inputs_unchanged"] = all(
            identity((stage/row["path"]).read_bytes()) == {key: row[key] for key in ("bytes", "sha256", "git_blob")}
            for row in report["trusted_inputs"])
        assert report["trusted_inputs_unchanged"]
        report["status"] = "PASS_STATIC_LINT_ONLY" if all(row["passed"] for row in report["stages"]) else "FAIL_STATIC_LINT"
    except Exception as error:
        report["status"] = "PREFLIGHT_INFRASTRUCTURE_FAILURE"
        report["failure"] = repr(error)
        raise
    finally:
        save()
    assert report["status"] == "PASS_STATIC_LINT_ONLY", "The genuine current linter rejected a source"


if __name__ == "__main__":
    main()
