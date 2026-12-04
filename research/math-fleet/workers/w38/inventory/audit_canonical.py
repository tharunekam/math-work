#!/usr/bin/env python3
"""Read public Git metadata; never execute code from the audited repositories."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import platform
import subprocess

BASE = Path(os.environ["GITHUB_WORKSPACE"])
OUT = BASE / "inventory-results"
OUT.mkdir(exist_ok=True)
SOURCE = Path(os.environ["RUNNER_TEMP"]) / "w38-canonical-upstream"
COMMANDS = []

def run(argv, cwd=None):
    proc = subprocess.run(argv, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=180)
    COMMANDS.append({"argv": argv, "cwd": str(cwd) if cwd else None,
                     "exit_status": proc.returncode,
                     "stdout_sha256": hashlib.sha256(proc.stdout.encode()).hexdigest(),
                     "stderr": proc.stderr})
    if proc.returncode:
        raise RuntimeError(f"Command failed with exit {proc.returncode}: {argv!r}")
    return proc.stdout

def write(name, data):
    text = json.dumps(data, ensure_ascii=False, indent=2) + "\n"
    (OUT / name).write_text(text)
    return hashlib.sha256(text.encode()).hexdigest()

try:
    run(["git", "-c", "credential.helper=", "clone", "--filter=blob:none",
         "--no-checkout", "--depth=1", "--single-branch", "--branch", "main",
         "https://github.com/lefttosolve2/open-math-agents.git", str(SOURCE)])
    commit = run(["git", "rev-parse", "HEAD"], SOURCE).strip()
    proof_tree = run(["git", "rev-parse", "HEAD:proofs"], SOURCE).strip()
    tree_text = run(["git", "ls-tree", "-r", "-z", "HEAD:proofs"], SOURCE)
    entries = []
    for record in tree_text.split("\0"):
        if not record:
            continue
        metadata, path = record.split("\t", 1)
        mode, kind, sha = metadata.split(" ")
        entries.append({"path": path, "mode": mode, "type": kind, "sha": sha})
    ids = sorted(e["path"][:-5] for e in entries
                 if e["type"] == "blob" and e["path"].endswith(".lean"))
    id_set = set(ids)
    assert len(ids) == len(id_set)
    statements_raw = run(["git", "show", "HEAD:data/statements.json"], SOURCE)
    statements = json.loads(statements_raw)
    missing = {key: value for key, value in statements.items() if key not in id_set}
    fork_heads_text = run(["git", "ls-remote", "--heads",
                          "https://github.com/tharunekam/open-math-agents.git"])
    fork_heads = [{"sha": row.split("\t")[0], "ref": row.split("\t")[1]}
                  for row in fork_heads_text.splitlines() if row]
    hashes = {}
    hashes["canonical_proofs.json"] = write("canonical_proofs.json", entries)
    hashes["canonical_ids.json"] = write("canonical_ids.json", ids)
    hashes["unproved_contributed_statements.json"] = write(
        "unproved_contributed_statements.json", missing)
    hashes["submission_fork_heads.json"] = write("submission_fork_heads.json", fork_heads)
    summary = {"schema_version": 1,
               "recorded_at": datetime.now(timezone.utc).isoformat(),
               "source_workflow_commit": os.environ["GITHUB_SHA"],
               "upstream_repository": "lefttosolve2/open-math-agents",
               "upstream_commit": commit, "upstream_proofs_tree": proof_tree,
               "statement_blob": run(["git", "rev-parse",
                                      "HEAD:data/statements.json"], SOURCE).strip(),
               "canonical_proof_count": len(ids),
               "contributed_statement_count": len(statements),
               "contributed_statements_without_canonical_proof": len(missing),
               "submission_fork_head_count": len(fork_heads),
               "output_sha256": hashes,
               "scope": "Read-only canonical inventory at one exact upstream commit. Missing canonical proof is only a candidate filter, not evidence of no open PR or claim.",
               "python": platform.python_version(), "status": "PASS"}
    write("INVENTORY_RECEIPT.json", summary)
    print(json.dumps(summary, indent=2))
finally:
    write("COMMANDS.json", COMMANDS)
