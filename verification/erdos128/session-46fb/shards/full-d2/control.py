#!/usr/bin/env python3
"""Bind the immutable full-plan selector and its exact per-job request."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from bundles import (binding, file_at, github_identity, read_json, require,
                     require_binding, shard_spec, validate_plan, validate_request)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--role", choices=tuple(f"s{i:02d}" for i in range(24)) + ("assembly",), required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    identity = github_identity()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo).decode().strip()
    require(head == identity["control_commit"], "Control checkout is not the workflow commit")
    prefix = "verification/erdos128/session-46fb/shards/full-d2/"
    active_path = file_at(repo, prefix + "active.json")
    active = read_json(active_path)
    require(active.get("whole_domain_binding") is True and active.get("scope") == "full_d2_core" and active.get("registered_stock_verdict") is None, "Original full D2 support scope is mandatory")
    require(active["plan"]["path"].startswith(prefix + "plans/"), "Plan is outside the owned selector directory")
    plan_path = file_at(repo, active["plan"]["path"])
    require_binding(plan_path, active["plan"])
    plan = validate_plan(read_json(plan_path))
    spec = plan["assembly"] if args.role == "assembly" else shard_spec(plan, args.role)
    request_path = file_at(repo, spec["request"]["path"])
    require_binding(request_path, spec["request"])
    validate_request(plan, spec, read_json(request_path), assembly=args.role == "assembly")
    for path in (active_path, plan_path, request_path):
        rel = path.relative_to(repo).as_posix()
        frozen = subprocess.check_output(["git", "show", head + ":" + rel], cwd=repo)
        require(frozen == path.read_bytes(), "Control bytes differ from the immutable commit")
    outputs = {"plan": plan_path.relative_to(repo).as_posix(),
               "request": request_path.relative_to(repo).as_posix(), "source": plan["source_commit"], "base": plan["source_base_commit"]}
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8") as out:
        for key, value in outputs.items():
            out.write(key + "=" + value + "\n")
    print(json.dumps({"role": args.role, "identity": identity, "plan": binding(plan_path), **outputs}, sort_keys=True))


if __name__ == "__main__":
    main()

