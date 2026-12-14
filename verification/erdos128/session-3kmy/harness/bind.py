#!/usr/bin/env python3
"""Bind one inertly prepared Fin10 request before any source installation."""
import argparse
import json
import os
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, require_binding
from validate import HARNESS, HARNESS_FILES, KIND, SCOPE, SESSION, validate_request

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    parser.add_argument("--active", default=HARNESS + "active.json")
    args = parser.parse_args()
    root = Path(args.repository).resolve()
    active_path = root / args.active
    if active_path.resolve() != (root / HARNESS / "active.json").resolve():
        raise ValueError("Only the isolated active selector is allowed")
    active = json.loads(active_path.read_bytes())
    path = active["request"]
    if (not isinstance(path, str) or not path.startswith(HARNESS + "requests/")
            or ".." in Path(path).parts or ":" in path or "\n" in path):
        raise ValueError("Invalid immutable request path")
    request_path = root / path
    if binding(request_path)["sha256"] != active["request_sha256"]:
        raise ValueError("Frozen request digest changed")
    request = json.loads(request_path.read_bytes())
    validate_request(request)
    if (active["source_commit"] != request["source_commit"]
            or active["repair_scope"] != SCOPE or active["kind"] != KIND
            or active["session_id"] != SESSION):
        raise ValueError("Selector scope or source changed")
    for name in HARNESS_FILES:
        require_binding(HERE / name, request["harness_files"][name])
    require_binding(HERE / "pins.json", request["pins"])
    print(json.dumps(active, sort_keys=True))
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            output.write("path=" + path + "\nsource=" + request["source_commit"] + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
