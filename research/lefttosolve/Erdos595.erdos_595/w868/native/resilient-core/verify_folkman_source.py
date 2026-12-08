#!/usr/bin/env python3
"""Compare the stored Folkman module against the actual accepted source and 595 bridge."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read(path, expected):
    data = path.read_bytes()
    got = digest(data)
    if got != expected:
        raise SystemExit(f"{path}: sha256 {got}, expected {expected}")
    return data

def rev(repo, name):
    return subprocess.check_output(["git", "-C", str(repo), "rev-parse", name], text=True).strip()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--canonical", required=True, type=Path)
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--metadata", required=True, type=Path)
    args = parser.parse_args()
    meta = json.loads(args.metadata.read_text(encoding="utf-8"))
    accepted = meta["accepted"]
    if rev(args.canonical, "HEAD") != accepted["commit"]:
        raise SystemExit("canonical checkout differs from the frozen accepted commit")
    if rev(args.canonical, "HEAD:" + accepted["path"]) != accepted["git_blob"]:
        raise SystemExit("canonical git blob differs from the frozen accepted file")
    whole = read(args.canonical / accepted["path"], accepted["sha256"])
    construction, marker, _ = whole.partition(b"theorem OMA.solution :")
    if not marker or b"private theorem folkman_of_indices" not in construction:
        raise SystemExit("the checked accepted construction could not be located")
    old = "import FormalConjectures.ErdosProblems.«596»".encode()
    new = "import FormalConjectures.ErdosProblems.«595»".encode()
    if construction.count(old) != 1:
        raise SystemExit("the sole 596 input import could not be identified")
    suffix = meta["bridge"]
    bridge = read(args.evidence / suffix["path"], suffix["sha256"])
    expected = construction.replace(old, new, 1) + bridge
    if expected.count(b"/-!") != 2:
        raise SystemExit("unexpected number of old module comments")
    expected = expected.replace(b"/-!", b"/-")
    anchor = b"import Mathlib.Combinatorics.Pigeonhole\n"
    if expected.count(anchor) != 1:
        raise SystemExit("unexpected import header")
    expected = expected.replace(anchor, anchor + b"\n/-! Finite Folkman construction and its application to triangle-free covers. -/\n", 1)
    out = meta["ordinary_source"]
    original = read(args.evidence / out["path"], out["sha256"])
    if expected != original:
        raise SystemExit("the ordinary FolkmanExact.lean is not the byte-exact generated proof")
    print(json.dumps({"accepted_sha256": digest(whole), "bridge_sha256": digest(bridge),
                      "module_sha256": digest(original), "module_bytes": len(original),
                      "equal": True}, sort_keys=True))

if __name__ == "__main__":
    main()
