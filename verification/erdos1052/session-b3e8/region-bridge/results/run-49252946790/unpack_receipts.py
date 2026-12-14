#!/usr/bin/env python3
"""Recover authenticated text bytes only; never executes a recovered file."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    payload = json.loads((here / "full-text-receipts.json").read_text())
    inventory = {row["path"]: row for row in json.loads((here / "archive-inventory.json").read_text())}
    args.output.mkdir(parents=True, exist_ok=False)
    for name, text in payload.items():
        path = PurePosixPath(name)
        if path.is_absolute() or ".." in path.parts or "\\" in name:
            raise RuntimeError("unsafe receipt name")
        data = text.encode("utf-8")
        expected = inventory[name]
        if len(data) != expected["bytes"] or hashlib.sha256(data).hexdigest() != expected["sha256"]:
            raise RuntimeError("receipt bytes changed: " + name)
        target = args.output.joinpath(*path.parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print(json.dumps({"exact_text_files_recovered": len(payload), "executed_files": 0}))


if __name__ == "__main__":
    main()
