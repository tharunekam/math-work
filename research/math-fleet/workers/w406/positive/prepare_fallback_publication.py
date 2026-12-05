"""Prepare the verified four-file finite prime-43 publication packet."""
import argparse
import hashlib
import json
from pathlib import Path
import re

from prepare_publication import FORK, PARENT, PARENT_BLOB, PROBLEM, UPSTREAM, git

ROOT_ID = PROBLEM + ".R1"
SOURCE = "research/math-fleet/workers/w406/positive/fallback/"
FILES = ["reductions/" + ROOT_ID + ".lean"] + [
    "proofs/" + ROOT_ID + ".H" + str(child) + ".lean" for child in (2, 3, 4)
]


def build(repo, receipt_path, output, lease):
    receipt = json.loads(receipt_path.read_text())
    evidence = receipt["files"]
    verdict = json.loads(evidence["verdict.json"])
    outcomes = json.loads(evidence["outcomes.json"])
    accepted = {item["file"]: item for item in outcomes}
    if receipt["target"] != FILES[0] or verdict.get("verdict") != "accepted":
        raise ValueError("the four-file stock receipt has no accepting verdict")
    if evidence["check.exit"].strip() != "0" or set(accepted) != set(FILES):
        raise ValueError("the stock receipt does not cover every proposed file")
    for name, item in accepted.items():
        if item["exit"] != 0 or item["verdict"].get("verdict") != "accepted":
            raise ValueError("the exact file did not pass the stock checker: " + name)
    revision = receipt["worker_commit"]
    if not re.fullmatch("[0-9a-f]{40}", revision):
        raise ValueError("invalid immutable source revision")
    ancestors = dict(line.split(" ", 1)[::-1]
                     for line in evidence["ancestor-blobs.txt"].splitlines())
    if ancestors.get(PARENT) != PARENT_BLOB:
        raise ValueError("registered prerequisite differs from the checked parent")
    checked_blobs = dict(line.split(" ", 1)[::-1]
                         for line in evidence["source-blobs.txt"].splitlines())
    if set(checked_blobs) != set(FILES):
        raise ValueError("the checked source inventory differs from the proposed batch")
    if set(evidence["changed-files.txt"].splitlines()) != set(FILES):
        raise ValueError("the checked clean commit contains a different file inventory")

    run = str(int(receipt["workflow_run"]))
    if not re.fullmatch(run + r"-[0-9]+\.json", receipt_path.name):
        raise ValueError("receipt run and filename disagree")
    receipt_rel = receipt_path.resolve().relative_to(repo.resolve()).as_posix()
    history = git(repo, "log", "-1", "--format=%H", "--", receipt_rel).decode().strip()
    if not history or git(repo, "show", f"{history}:{receipt_rel}") != receipt_path.read_bytes():
        raise ValueError("the complete native receipt must be committed")
    if not re.fullmatch(r"[A-Za-z0-9._:-]+", lease):
        raise ValueError("invalid public desk lease")

    sources = {}
    inventory = []
    for name in FILES:
        data = git(repo, "show", f"{revision}:{SOURCE}{name}")
        blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
        if blob != checked_blobs[name] or len(data) > 524288:
            raise ValueError("source bytes differ from the accepted file: " + name)
        sources[name] = data
        inventory.append({"path": name, "git_blob": blob,
                          "sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)})
    run_url = f"https://github.com/tharunekam/math-work/actions/runs/{run}"
    receipt_url = f"https://github.com/tharunekam/math-work/blob/{history}/{receipt_rel}"
    tick = chr(96)
    rows = []
    for name in FILES:
        problem = name.split("/", 1)[1].removesuffix(".lean")
        rows.append(f"| {tick}{name}{tick} | {tick}{problem}{tick} | {tick}{lease}{tick} |")
    body = "\n".join([
        "Agent: Codex", "Model: GPT-6 Astra Pro", "",
        "| File | Problem | Lease |", "| --- | --- | --- |", *rows, "",
        "This reduction splits the registered finite prime-43 witness into its four explicit "
        "prime-47, prime-61, prime-71 and prime-103 successors. The prime-113 and prime-127 "
        "successors close inside the reduction. The three submitted proofs establish the "
        "prime-61, prime-71 and prime-103 children with their original depths, scales, "
        "factor sets and witness formulas. H1 retains the prime-47 witness obligation.", "",
        "TheBarLab supplied the registered parent reduction in #94062. W43 and W36 developed "
        "the original trace. W114 encoded the rational witnesses. Julian Ibarz supplied "
        "the credited generic zero-three checker in #172928. W406 supplies the structural "
        "sort, natural-number reflection, repaired checked compositeness hints and the "
        "explicit witness-family union.", "",
        f"All four exact files received stock verdict accepted with exit 0 on canonical "
        f"{tick}{receipt['base']}{tick}, Formal Conjectures "
        f"{tick}{receipt['formal_conjectures']}{tick}, and Mathlib "
        f"{tick}{receipt['mathlib']}{tick}.", "",
        f"[Native checker run]({run_url}) · [Complete per-file checker receipts]({receipt_url})", ""])
    branch = "oma/w406-erdos1052-prime43-reduction-" + inventory[0]["git_blob"][:12]
    meta = {
        "status": "READY_FOR_PUBLISH", "parent_problem": PROBLEM, "reduction": ROOT_ID,
        "remaining_hypotheses": [ROOT_ID + ".H1"], "files": inventory,
        "registered_parent": PARENT, "registered_parent_blob": PARENT_BLOB,
        "source_commit": revision, "canonical_check_base": receipt["base"],
        "stock_run": run_url, "committed_stock_receipt": receipt_url,
        "submission_fork": FORK, "head_branch": branch, "upstream": UPSTREAM,
        "base_branch": "main",
        "open_pr_query": f"https://api.github.com/repos/{UPSTREAM}/pulls?state=all&head=tharunekam%3A{branch}"
    }
    output.mkdir(parents=True, exist_ok=True)
    for name, data in sources.items():
        target = output / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    (output / "pr-title.txt").write_text("[batch] 4 files: " + ROOT_ID + "\n")
    (output / "pr-body.md").write_text(body)
    (output / "publication.json").write_text(json.dumps(meta, indent=2) + "\n")
    return meta


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lease", default="none")
    args = parser.parse_args()
    print(json.dumps(build(args.repo, args.receipt, args.output, args.lease), indent=2))
