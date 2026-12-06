"""Construct real signed-publisher intake entries from immutable successful worker receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess


FOLDER = "verification/oma-publication"
PARENT = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1"
NAMESPACE = "OMA.R_" + PARENT.replace(".", "_")
PARENT_PATH = "reductions/" + PARENT + ".lean"
PARENT_BLOB = "74967d26e32a29e4d27f9740ee49e2b831827184"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PROOF_DIGESTS = {
    "w867": "e3a88c451e8eebecc245d55c86ca666721cb48b692a06b523872ba79ef950b1b",
    "w874": "e0f7eff406e3123efa579dc7e203e1aff2e96a4fe8abb3eee97cfb07facdecc5",
    "w875": "4bbdb2297975479883cc49ccd6a5d6fd26f73d852c1927157f62256ffc96aa2a",
}


def git(repository, *args, data=None):
    return subprocess.check_output(["git", "-C", str(repository), *args], input=data)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def build_row(worker_repo, clean_repo, receipt_commit, receipt_root, lane, case, run):
    if not re.fullmatch(r"[0-9a-f]{40}", receipt_commit) or not run.isdigit():
        raise ValueError("An immutable worker commit and a GitHub Actions run number are required")
    problem = PARENT + f".H{case}"
    proof_path = f"proofs/{problem}.lean"
    source_path = f"research/math-fleet/workers/{lane}/{proof_path}"
    def receipt(name):
        return git(worker_repo, "show", f"{receipt_commit}:{receipt_root}/{name}")
    def field(name):
        return receipt(name).decode().strip()
    if field("job-outcome") != "success" or field("check.exit") != "0":
        raise ValueError("The official checker has not returned a successful receipt")
    if not re.search(r"\bversion 4[.]33[.]1(?:,|\s|\))", field("lean-version"), re.IGNORECASE):
        raise ValueError("The official receipt must identify pinned Lean 4.33.1")
    command = "bash tools/check.sh " + proof_path + " ../results/verdict.json"
    if field("command") != command or field("diff") != "A\t" + proof_path:
        raise ValueError("Unexpected checker command or submission diff")
    source_commit = field("worker-head")
    clean_commit = field("tested-commit")
    base = field("upstream-base")
    if any(not re.fullmatch(r"[0-9a-f]{40}", x) for x in [source_commit, clean_commit, base]):
        raise ValueError("The checker must identify the worker, clean commit and parent by hash")
    raw = git(worker_repo, "show", f"{source_commit}:{source_path}")
    blob = git(worker_repo, "rev-parse", f"{source_commit}:{source_path}").decode().strip()
    if digest(raw) != PROOF_DIGESTS[lane]:
        raise ValueError("These bytes differ from the independently reviewed worker proof")
    if field("proof-sha256").split() != [digest(raw), proof_path]:
        raise ValueError("Worker source differs from the file seen by the runner")
    if git(clean_repo, "show", f"{clean_commit}:{proof_path}") != raw or git(clean_repo, "rev-parse", clean_commit+"^").decode().strip() != base:
        raise ValueError("The reproducible submission commit differs from the successful build")
    expected_diff = "A\t" + proof_path
    if git(clean_repo, "diff-tree", "--no-commit-id", "--name-status", "-r", base, clean_commit).decode().strip() != expected_diff:
        raise ValueError("The clean submission must add the exact one registered file")
    catalog = json.loads(git(clean_repo, "show", f"{base}:data/catalog.json"))
    if catalog["meta"]["upstreamCommit"] != FORMAL:
        raise ValueError("The catalog changed the formal-conjectures environment")
    if git(clean_repo, "rev-parse", f"{base}:{PARENT_PATH}").decode().strip() != PARENT_BLOB:
        raise ValueError("The registered parent reduction changed")
    raw_verdict = receipt("verdict.json")
    verdict = json.loads(raw_verdict)
    if not (verdict.get("ok") is True and verdict.get("verdict") == "accepted" and verdict.get("file") == proof_path and verdict.get("target") == NAMESPACE+f".H{case}" and verdict.get("polarity") == "proof"):
        raise ValueError("The official verdict must accept the exact reduction hypothesis")
    if verdict.get("prerequisite") and verdict["prerequisite"] != PARENT_PATH:
        raise ValueError("The checker bound a different prerequisite")
    verdict_path = f"{receipt_root}/verdict.json"
    row = dict(path=proof_path, source=f"{FOLDER}/{proof_path}", receipt=f"{FOLDER}/receipts/{problem}.json",
               sha256=digest(raw), receipt_sha256=digest(raw_verdict), kind="new exact proof",
               blob=blob, source_commit=source_commit, source_branch=f"research/math-fleet/{lane}",
               source_path=source_path, checked_against=base, formal_commit=FORMAL, mathlib_commit=MATHLIB,
               checker_run=f"https://github.com/tharunekam/math-work/actions/runs/{run}", author_worker=lane,
               prerequisite_path=PARENT_PATH, prerequisite_blob=PARENT_BLOB, verified_clean_commit=clean_commit,
               receipt_source_commit=receipt_commit, receipt_source_path=verdict_path,
               receipt_source_blob=git(worker_repo, "rev-parse", f"{receipt_commit}:{verdict_path}").decode().strip())
    return row


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("worker_repo",type=Path)
    ap.add_argument("clean_repo",type=Path)
    ap.add_argument("receipt_commit")
    ap.add_argument("lane",choices=["w867","w874","w875"])
    ap.add_argument("receipt_name",help="RUN-ATTEMPT from the receipt directory")
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    run,attempt=args.receipt_name.split("-")
    if not attempt.isdigit(): raise ValueError("invalid Actions attempt")
    case={"w867":1,"w874":2,"w875":3}[args.lane]
    root=f"research/math-fleet/workers/{args.lane}/receipts/{args.receipt_name}"
    row=build_row(args.worker_repo,args.clean_repo,args.receipt_commit,root,args.lane,case,run)
    args.output.write_text(json.dumps(row,indent=2,ensure_ascii=False)+"\n")


if __name__=="__main__":
    main()
