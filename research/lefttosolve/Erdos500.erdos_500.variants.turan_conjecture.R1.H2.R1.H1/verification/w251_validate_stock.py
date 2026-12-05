"""Validate a downloaded W251 stock Actions results directory, entirely offline."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

STEP = "Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H1"
PARENT = STEP.rsplit(".", 1)[0]
ITEM = f"proofs/{STEP}.lean"
MODULE = "R_" + PARENT.replace(".", "_")
CHECKER = "d42473bb9fefd18f84fceeeb992107c3a10aae25"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
# SHA-256 of the name/revision TSV generated from FORMAL's pinned lake-manifest.json.
PACKAGES = "d23474e306c993a380abb4d5c729962624d26a227944f257adb904365912ae1d"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
INPUT_BLOBS = {
    "tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
    "tools/oma_audit.lean": "9015b86e89b0de2725b18088f46a3bdc330b3a7b",
    "data/catalog.json": "a9ce8999fa8f93813d0477e74a15f82f63133996",
    "reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.lean": "ede40253cb2f972756e56689348b271482ae927d",
    f"reductions/{PARENT}.lean": "150353c688c29e9b982a757a21896730c6c98c3d",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate_fork(repo, head, base, proof):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])

    require(all(re.fullmatch(r"[0-9a-f]{40}", s) for s in (head, base)), "expected full fork object IDs")
    header = git("cat-file", "-p", head).split(b"\n\n", 1)[0].splitlines()
    require([line[7:].decode() for line in header if line.startswith(b"parent ")] == [base],
            "fork commit must have exactly the specified upstream parent")
    changes = git("diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base, head, "--")
    require(changes == b"A\0" + ITEM.encode() + b"\0", "fork must add exactly the registered proof")
    entry = git("ls-tree", head, "--", ITEM).decode().split()
    require(entry[:2] == ["100644", "blob"] and git("cat-file", "blob", entry[2]) == proof,
            "fork proof mode or bytes differ from the checked file")
    check_paths = [*INPUT_BLOBS, "tools/step-disproofs-enabled"]
    rows = git("ls-tree", "-r", base, "--", *check_paths).decode().splitlines()
    actual = {name: entry.split()[2] for line in rows for entry, name in [line.split("\t", 1)]}
    expected = dict(INPUT_BLOBS)
    # The reviewed second catalogue changes no Erdős 500 row, metadata or prerequisite.
    if actual.get("data/catalog.json") == "9c9b1d20803851094031450fef9edfa7c1ff393a":
        expected["data/catalog.json"] = actual["data/catalog.json"]
    differences = [f"{path}: expected {expected.get(path, '<absent>')}, found {actual.get(path, '<absent>')}"
                   for path in check_paths if actual.get(path) != expected.get(path)]
    if differences:
        raise ValueError(f"upstream verification inputs changed at {base}: " + "; ".join(differences) +
                         ". Compare the changed checker, prerequisites or feature switch against upstream, "
                         "then refresh the validated fingerprints and rerun.")


def validate(args):
    def read(name):
        return (args.results / name).read_text(encoding="utf-8")
    receipt = json.loads(read("receipt.json"))
    raw = json.loads(read("verdict.json"))
    lint = json.loads(read("lint.json"))
    check_log = read("check.log")
    code = read("exit-code.txt").strip()
    require(type(receipt["exit_code"]) is int and receipt["exit_code"] == 0 and code == "0",
            f"stock checker exit {code}; verdict {raw.get('verdict')}: {raw.get('reason')}")
    require(raw == receipt["verdict"], "raw verdict differs from embedded verdict")
    fields = {"file": ITEM, "type": "step", "problem": STEP, "kind": "open", "polarity": "proof",
              "theorem": "OMA.solution", "imports": "OMAReductions." + MODULE, "errors": [],
              "target": "OMA." + MODULE + ".H1", "prerequisite": f"reductions/{PARENT}.lean",
              "needsReduction": PARENT}
    for verdict in (lint, raw):
        require(verdict["ok"] is True and all(verdict.get(k) == v for k, v in fields.items()),
                "official problem, prerequisite, target, or lint verdict mismatch")
    require(raw["verdict"] == "accepted" and raw["reason"] ==
            "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "kernel verdict rejected")
    audit = raw["log"]
    require(len(re.findall(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", audit)) == 1, "missing or repeated kernel audit marker")
    matches = re.findall(r"(?m)^'OMA\.solution' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", audit)
    require(len(matches) == 1, "missing or repeated OMA.solution axiom report")
    axioms = {name.strip() for name in matches[0].split(",") if name.strip()}
    require(axioms <= ALLOWED, f"unapproved axioms: {sorted(axioms - ALLOWED)}")
    require(not re.search(r"(?im)\b(?:warning|error|fatal):|\bsorryAx\b|failed to create thread", check_log + "\n" + audit),
            "checker or kernel log contains a diagnostic")
    require(re.fullmatch(r"[0-9a-f]{40}", args.worker), "expected a full worker/workflow commit")
    bindings = (args.fork_repo, args.fork_head, args.fork_base)
    if args.mode == "worker":
        require(not any(bindings), "fork bindings require --mode clean-fork")
        require(not ({"workflow_commit", "submission_commit"} & receipt.keys()) and
                "worker_commit" in receipt, "receipt is not in worker stock format")
        require(receipt["worker_commit"] == args.worker, "worker commit mismatch")
        require(not (args.results / "fork-diff.tsv").exists(), "worker artifact contains a fork diff")
        checker = CHECKER
    else:
        require(all(bindings), "clean-fork mode requires --fork-repo, --fork-head and --fork-base")
        require("worker_commit" not in receipt and {"workflow_commit", "submission_commit"} <= receipt.keys(),
                "receipt is not in clean-fork stock format")
        require(receipt["workflow_commit"] == args.worker, "workflow commit mismatch")
        require(receipt["submission_commit"] == args.fork_head, "submission commit mismatch")
        require((args.results / "fork-diff.tsv").read_bytes() == f"A\t{ITEM}\n".encode(),
                "raw fork-diff.tsv must contain exactly one addition for the registered proof")
        checker = args.fork_base
    require(receipt["checker"] == checker, f"checker mismatch: expected {checker}, found {receipt['checker']}")
    if args.mode == "clean-fork" or "memory_scope" in receipt:
        scope = read("memory-scope.txt").strip()
        require(receipt.get("memory_scope") == scope and
                scope in {"MemoryMax=6G MemorySwapMax=0", "Default hosted runner limit"},
                "recorded memory scope differs from the workflow log")
    require(receipt["run"] == f"https://github.com/tharunekam/math-work/actions/runs/{args.run_id}", "Actions run mismatch")
    require(receipt["formal_conjectures"] == FORMAL and
            receipt["mathlib"] == MATHLIB and receipt["lean"] == LEAN == read("lean-version.txt").strip(),
            "checker or Lean toolchain mismatch")
    require(digest((args.results / "packages.tsv").read_bytes()) == PACKAGES, "package revisions mismatch")
    cmd = receipt["command"]
    require(len(cmd) == 4 and cmd[:3] == ["bash", "tools/check.sh", ITEM] and
            Path(cmd[3]).is_absolute() and Path(cmd[3]).parts[-2:] == ("results", "verdict.json"),
            "stock checker command mismatch")
    proof = args.proof.read_bytes()
    sha = digest(proof)
    require(receipt["proof_path"] == ITEM and receipt["proof_sha256"] == sha and receipt["bytes"] == len(proof)
            and read("candidate.sha256").strip() == f"{sha}  checker/{ITEM}", "candidate bytes or path mismatch")
    if args.mode == "clean-fork":
        validate_fork(*bindings, proof)
    return {"mode": args.mode, "run": receipt["run"], "worker": args.worker, "checked_path": ITEM,
            "sha256": sha, "axioms": sorted(axioms), "checker": checker, "fork_head": args.fork_head}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("--mode", choices=["worker", "clean-fork"], required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--worker", required=True)
    parser.add_argument("--run-id", required=True, type=int)
    parser.add_argument("--fork-repo", type=Path)
    parser.add_argument("--fork-head")
    parser.add_argument("--fork-base")
    try:
        print(json.dumps(validate(parser.parse_args()), sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as err:
        print(f"W251 receipt rejected: {err}", file=sys.stderr)
        sys.exit(1)
