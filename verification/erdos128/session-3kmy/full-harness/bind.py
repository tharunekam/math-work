#!/usr/bin/env python3
"""Bind an active selector, frozen request and every local executable before bootstrap."""
import argparse
import json
import os
from pathlib import Path
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from common import binding, relative, require_binding
from validate import HARNESS, KIND, SCOPE, SESSION, require, validate_request

HERE = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repository", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
    selector = json.loads((HERE / "active.json").read_bytes())
    require(selector.get("schema_version") == 1 and selector.get("kind") == KIND
            and selector.get("repair_scope") == SCOPE and selector.get("session_id") == SESSION,
            "Wrong active selector")
    require(selector["request"].startswith(HARNESS + "requests/"), "Selector escapes request directory")
    path = relative(repo, selector["request"])
    require(binding(path)["sha256"] == selector["request_sha256"], "Frozen request SHA mismatch")
    request = json.loads(path.read_bytes())
    validate_request(request)
    require(request["source_commit"] == selector["source_commit"], "Selector/source mismatch")
    for name, expected in request["harness_files"].items():
        require_binding(HERE / name, expected)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf8") as out:
            out.write("source=" + request["source_commit"] + "\npath=" + selector["request"] + "\n")
    print(json.dumps({"source_commit": request["source_commit"], "request": selector["request"],
                      "request_sha256": selector["request_sha256"]}, sort_keys=True))


if __name__ == "__main__":
    main()
