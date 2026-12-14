#!/usr/bin/env python3
"""Read-only comparison of a chosen fetched upstream commit with the frozen stock inputs."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--git-dir", required=True)
parser.add_argument("--head", required=True)
parser.add_argument("--request", type=Path, required=True)
args = parser.parse_args()
request = json.loads(args.request.read_bytes())
git = ["git", "--git-dir", args.git_dir]
def read(*argv):
    return subprocess.check_output(git + list(argv), text=True).strip()
head = read("rev-parse", args.head + "^{commit}")
rows = request["upstream"]["trusted_files"] + request["canonical"]
paths = [row["path"] for row in rows]
tree = read("ls-tree", "-r", head, "--", *paths)
actual = {line.split("\t", 1)[1]: line.split()[2] for line in tree.splitlines()}
comparison = [{"path": row["path"], "expected_git_blob": row["git_blob"],
               "observed_git_blob": actual.get(row["path"]),
               "identical": actual.get(row["path"]) == row["git_blob"]} for row in rows]
tools_tree = read("rev-parse", head + ":tools")
candidate = request["candidate"]["path"]
parent_proof = "proofs/" + request["candidate"]["expected"]["problem"].rsplit(".R", 1)[0] + ".lean"
same = all(row["identical"] for row in comparison)
tools_same = tools_tree == request["upstream"]["tools_tree"]
result = {"schema": "e107-stock-upstream-input-comparison-v1",
          "observed_at_utc": datetime.now(timezone.utc).isoformat(),
          "baseline": request["upstream"]["commit"], "compared_head": head,
          "method": "Native Git tree/blob identities at immutable commits. SHA-256 file bytes were not rehashed.",
          "trusted_files": len(request["upstream"]["trusted_files"]),
          "canonical_files": len(request["canonical"]),
          "all_input_blobs_identical": same, "tools_tree_identical": tools_same,
          "baseline_tools_tree": request["upstream"]["tools_tree"], "current_tools_tree": tools_tree,
          "candidate_path": candidate, "candidate_present": bool(read("ls-tree", head, "--", candidate)),
          "direct_parent_proof_path": parent_proof,
          "direct_parent_proof_present": bool(read("ls-tree", head, "--", parent_proof)),
          "changes": [row for row in comparison if not row["identical"]], "inputs": comparison,
          "stock_or_lean_execution": False, "remote_mutations": False}
print(json.dumps(result, indent=2, sort_keys=True))
