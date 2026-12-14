#!/usr/bin/env python3
"""Validate the immutable active request; never write an activation selector."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

PREFIX = "verification/erdos128/session-1a4f/verification/hosted/"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    args = parser.parse_args()
    root = args.repository.resolve()
    active = json.loads((root / PREFIX / "active.json").read_bytes())
    path = active["request"]
    assert re.fullmatch(re.escape(PREFIX) + r"requests/[A-Za-z0-9_-]+\.json", path)
    raw = (root / path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == active["request_sha256"]
    request = json.loads(raw)
    assert request["source_commit"] == active["source_commit"]
    assert re.fullmatch(r"[0-9a-f]{40}", request["source_commit"])
    assert request["kind"] == "E128_D0_NUMERIC_PILOTS"
    assert request["status"] == "SOURCE_FROZEN_PENDING_LEAN"
    assert request["alpha"] == "2/5"
    print(json.dumps(active, sort_keys=True))
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            output.write("request=" + path + "\nsource=" + request["source_commit"] + "\n")


if __name__ == "__main__":
    main()
