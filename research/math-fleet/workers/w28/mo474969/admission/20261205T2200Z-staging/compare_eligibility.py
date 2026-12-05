#!/usr/bin/env python3
"""Compare one MO-474969 statement on full and batch-staged stock inputs.

Usage: python3 compare.py CANONICAL_GIT PACKET_GIT [--base COMMIT] [--project]
Without --project the proposal must already be on the selected canonical commit.
With --project only the original proposal is supplied locally if it is absent.
All output is local. Neither repository is changed. No network is needed.
"""
import argparse
import hashlib
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

TARGET = "mo-474969"
PROPOSAL = "content/proposals/" + TARGET + ".json"
STATEMENT = "statements/" + TARGET + ".lean"
PACKET = "f8c48f00f8a2bf987d57770f508fb36366f513ee"
ROOT = "research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/"
RECORDED = {
    ".github/workflows/batch-pr.yml": "7d6082eee50e20416eb56b5fde06ab916a30f24d",
    "tools/batch_pr.sh": "7070433eaf3ebdd9b9f375a32e22602be757fb7e",
    "tools/batch_check.sh": "e85399f5ac134e0734ada759c5737f37d59776b7",
    "tools/proof_checkout.py": "a13369755aaf056681e56e446673c55d7fbd145d",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
}
def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def place(root, name, data):
    destination = root / name
    destination.parent.mkdir(exist_ok=True, parents=True)
    destination.write_bytes(data)

def run_lint(root):
    proc = subprocess.run([sys.executable, "-I", "tools/lint.py", STATEMENT, "data/catalog.json"],
                          cwd=root, capture_output=True)
    if proc.stderr:
        sys.stderr.buffer.write(proc.stderr)
    verdict = json.loads(proc.stdout)
    if proc.returncode != int(not verdict["ok"]):
        raise RuntimeError("could not obtain an ordinary stock lint verdict")
    return verdict

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("packet", type=Path)
    parser.add_argument("--base", default="0c63641318ad3fd3be36316dd8f72454913f322a")
    parser.add_argument("--project", action="store_true")
    args = parser.parse_args()
    base = args.base
    if not re.fullmatch(r"[0-9a-f]{40}", base):
        parser.error("select the exact 40-digit canonical commit")
    tooling = {name: git(args.canonical, "rev-parse", base + ":" + name).decode().strip()
               for name in RECORDED}
    # A future batch-staging fix requires re-reading that code and adjusting this experiment.
    if tooling != RECORDED:
        raise SystemExit("upstream staging or lint changed; re-audit before labeling the views: " + str(tooling))
    admitted = bool(git(args.canonical, "ls-tree", base, "--", PROPOSAL))
    if not admitted and not args.project:
        raise SystemExit("proposal is absent on this base; use --project only for an explicitly prospective comparison")
    proposal = (git(args.canonical, "show", base + ":" + PROPOSAL) if admitted else
                git(args.packet, "show", PACKET + ":" + ROOT + "admission/mo-474969.json"))
    if json.loads(proposal)["id"] != TARGET:
        raise ValueError("wrong proposal ID")
    statement = git(args.packet, "show", PACKET + ":" + ROOT + "proof/" + STATEMENT)
    if hashlib.sha256(statement).hexdigest() != "1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac":
        raise ValueError("the public packet statement changed")
    inputs = ["tools/lint.py", "tools/proof_checkout.py", "tools/large_proofs.txt",
              "data/catalog.json", "data/extra.json", "data/extra2.json", "data/extra3.json.gz",
              "data/placeholders.json"]
    with tempfile.TemporaryDirectory(prefix="spiga-eligibility-") as temporary:
        root = Path(temporary)
        for name in inputs:
            place(root, name, git(args.canonical, "show", base + ":" + name))
        place(root, STATEMENT, statement)
        prerequisites = subprocess.check_output([sys.executable, "-I", "tools/proof_checkout.py",
                                                 "--prerequisites", STATEMENT], cwd=root).decode().split()
        if prerequisites:
            raise ValueError("stock staging now supplies extra statement inputs: " + str(prerequisites))
        staged = run_lint(root)
        place(root, PROPOSAL, proposal)
        full = run_lint(root)
    print(json.dumps({"canonical": base, "proposal_present_on_canonical": admitted,
                      "projected": not admitted, "stock_tools": tooling, "tested_path": STATEMENT,
                      "staged_prerequisites": prerequisites, "batch_staged_lint": staged,
                      "full_tree_lint": full, "only_input_changed": PROPOSAL}, indent=2))
    if not full["ok"]:
        raise SystemExit("full-tree statement itself fails the stock linter")
    if not staged["ok"] and staged["errors"] != [TARGET + " is not a problem waiting for a statement"]:
        raise SystemExit("the staged failure has an additional or different cause")

if __name__ == "__main__":
    main()
