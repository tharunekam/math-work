#!/usr/bin/env python3
"""Record exact local source materialization in the unchanged runner's Git store."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import (authenticate_materialization, binding, copy_file, file_at, github_identity, read_json,
                     require, require_binding, validate_plan)
from common import Recorder, utc, write_json


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--plan", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    identity = github_identity()
    require(repo == Path(identity["workspace"]) / "control", "Wrong source object store")
    plan_path = Path(args.plan).resolve()
    require(plan_path.is_relative_to(repo), "Plan is outside the control checkout")
    plan = validate_plan(read_json(plan_path))
    control_paths = [plan_path]
    control_paths += [file_at(repo, entry["path"]) for entry in plan["source_materialization"].values()]
    for path in control_paths:
        raw = subprocess.check_output(["git", "show", identity["control_commit"] + ":" + path.relative_to(repo).as_posix()], cwd=repo)
        require(raw == path.read_bytes(), "Source materialization control bytes are not immutable")
    rec = Recorder(args.output)
    require(rec.root == Path(identity["workspace"]) / "e128-source", "Wrong materialization receipt directory")
    copy_file(plan_path, rec.root, "plan.json")
    for key, name in (("request", "request.json"), ("materializer", "materialize.py"), ("commit_payload", "commit-payload.txt")):
        source = file_at(repo, plan["source_materialization"][key]["path"])
        require_binding(source, plan["source_materialization"][key])
        copy_file(source, rec.root, "control/" + name)
    result = {"kind": "E128_DERIVED_SOURCE_REPLAY", "status": "running", "identity": identity,
              "plan": binding(plan_path), "started_at_utc": utc(), "lean_compilation_performed": False}
    try:
        _, raw, _ = rec.run("frozen-workload", ["git", "show", plan["source_base_commit"] + ":" + plan["workload"]["gzip"]["path"]],
                            cwd=repo, timeout=60)
        (rec.root / "workload.json.gz").write_bytes(raw)
        require_binding(rec.root / "workload.json.gz", plan["workload"]["gzip"])
        rec.run("materialize-exact-source", ["python3", "-I", repo / plan["source_materialization"]["materializer"]["path"],
            "--repository", repo, "--request", repo / plan["source_materialization"]["request"]["path"],
            "--output", rec.root / "materialization.json", "--write"], cwd=identity["workspace"], timeout=300)
        result.update(status="materialized", materialization=binding(rec.root / "materialization.json"))
        write_json(rec.root / "result.json", result)
        rec.index()
        authenticate_materialization(rec.root, plan, identity)
    except Exception as exc:
        result.update(status="failed", error=f"{type(exc).__name__}: {exc}")
    finally:
        result["ended_at_utc"] = utc()
        write_json(rec.root / "result.json", result)
        rec.index()
    print(json.dumps(result, sort_keys=True))
    return 0 if result["status"] == "materialized" else 1


if __name__ == "__main__":
    sys.exit(main())
