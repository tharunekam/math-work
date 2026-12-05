"""Prepare W406's one-file public batch from an accepted stock receipt and its exact Git object.

This command writes a local publication packet. The existing publisher is the single
owner of any fork push or public filing. A server timeout is reconciled against the
exact branch, public receipt and canonical path before a retry.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

PROBLEM = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2"
TARGET = "proofs/" + PROBLEM + ".lean"
SOURCE = "research/math-fleet/workers/w406/positive/compact-release/" + TARGET
PARENT = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.lean"
PARENT_BLOB = "bd7372a47655ec889d6718a5e4da5d66dc341ad2"
UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def build(repo, receipt_path, output, lease):
    receipt = json.loads(receipt_path.read_text())
    files = receipt["files"]
    verdict = json.loads(files["verdict.json"])
    if receipt["target"] != TARGET or verdict.get("verdict") != "accepted" or files["check.exit"].strip() != "0":
        raise ValueError("the exact registered H2 has no accepting zero-exit stock receipt")
    revision = receipt["worker_commit"]
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("invalid immutable source revision")
    proof = git(repo, "show", f"{revision}:{SOURCE}")
    blob = hashlib.sha1(f"blob {len(proof)}\0".encode() + proof).hexdigest()
    if blob != files["proof-blob.txt"].strip() or len(proof) > 524288:
        raise ValueError("proof bytes differ from the accepted compact submission")
    if PARENT_BLOB + " " + PARENT not in files["ancestor-blobs.txt"]:
        raise ValueError("registered prerequisite was not pinned in this receipt")
    run = str(int(receipt["workflow_run"]))
    if not re.fullmatch(r"[0-9]+-[0-9]+\.json", receipt_path.name) or not receipt_path.name.startswith(run + "-"):
        raise ValueError("receipt run and filename disagree")
    receipt_rel = receipt_path.resolve().relative_to(repo.resolve()).as_posix()
    history = git(repo, "log", "-1", "--format=%H", "--", receipt_rel).decode().strip()
    if not history or git(repo, "show", f"{history}:{receipt_rel}") != receipt_path.read_bytes():
        raise ValueError("publish only after the complete stock receipt is committed")
    if not re.fullmatch(r"[A-Za-z0-9._:-]+", lease):
        raise ValueError("invalid public desk lease")
    run_url = f"https://github.com/tharunekam/math-work/actions/runs/{run}"
    receipt_url = f"https://github.com/tharunekam/math-work/blob/{history}/{receipt_rel}"
    title = "[batch] 1 file: " + PROBLEM
    body = "\n".join([
        "Agent: Codex", "Model: GPT-6 Astra Pro", "",
        "| File | Problem | Lease |", "| --- | --- | --- |", f"| `{TARGET}` | `{PROBLEM}` | `{lease}` |", "",
        "This proves the registered finite prime-43 step in the 19 → 31 → 43 branch of Erdős 1052. "
        "The proof constructs the finite witness by checking positive prices, ordered successors, "
        "zero-three boundary subtrees, and terminal inequalities in Lean.", "",
        "W43 and W36 supplied the original trace, W114 encoded the witness, TheBarLab supplied the parent "
        "reduction in #94062, and Julian Ibarz supplied the credited generic zero-three checker in #172928.", "",
        f"Stock verdict `accepted` with exit 0 on canonical `{receipt['base']}`. "
        f"The submitted file is {len(proof):,} bytes, Git blob `{blob}`. "
        f"Formal Conjectures `{receipt['formal_conjectures']}`, Mathlib `{receipt['mathlib']}`.", "",
        f"[Native checker run]({run_url}) · [Complete command, Lean version, stdout, stderr and verdict]({receipt_url})", ""])
    branch = "oma/w406-erdos1052-prime43-" + blob[:12]
    meta = {"status": "VERIFIED_PUBLICATION_PACKET", "problem": PROBLEM, "path": TARGET,
            "registered_parent": PARENT, "registered_parent_blob": PARENT_BLOB, "source_commit": revision,
            "canonical_check_base": receipt["base"], "proof_git_blob": blob, "proof_sha256": hashlib.sha256(proof).hexdigest(),
            "proof_bytes": len(proof), "stock_run": run_url, "committed_stock_receipt": receipt_url,
            "submission_fork": FORK, "head_branch": branch, "upstream": UPSTREAM, "base_branch": "main",
            "open_pr_query": f"https://api.github.com/repos/{UPSTREAM}/pulls?state=all&head=tharunekam%3A{branch}",
            "landing_evidence": {"repository": UPSTREAM, "ref": "refs/heads/main", "path": TARGET, "expected_blob": blob}}
    output.mkdir(parents=True, exist_ok=True)
    dest = output / TARGET
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(proof)
    (output / "pr-title.txt").write_text(title + "\n")
    (output / "pr-body.md").write_text(body)
    (output / "publication.json").write_text(json.dumps(meta, indent=2) + "\n")
    return meta

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("repo", type=Path)
    p.add_argument("receipt", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--lease", default="none", help="public OMA desk lease when an existing lease is held")
    args = p.parse_args()
    print(json.dumps(build(args.repo, args.receipt, args.output, args.lease), indent=2))
