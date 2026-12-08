"""Check one registered reduction and its companion proof in dependency order."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--fork-head", metavar="SHA",
                    help="recheck an existing two-commit submission at its exact public head")
args = parser.parse_args()

work = Path("checker").resolve()
packet = Path("research/verification/erdos1052/odd-multiplier-reduction").resolve()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
request = json.loads((packet / "request.json").read_text())
session = request["session"]
identifier = request["reduction_id"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
items = (("reduction", "reductions/" + identifier + ".lean"),
         ("proof", "proofs/" + identifier + ".H1.lean"))

def require(condition, message):
    if not condition:
        raise ValueError(message)

def git(*args):
    return subprocess.check_output(["git", *args], cwd=work, text=True).strip()

def digest(source):
    return hashlib.sha256(source).hexdigest()

def capture(label, command, destination):
    completed = subprocess.run(command, cwd=work, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    (destination / (label + ".stdout")).write_bytes(completed.stdout)
    (destination / (label + ".stderr")).write_bytes(completed.stderr)
    (destination / (label + "-command.json")).write_text(json.dumps(
        {"command": command, "exit": completed.returncode}, indent=2) + "\n")
    if completed.returncode:
        print(completed.stdout.decode(errors="replace")[-5000:])
        print(completed.stderr.decode(errors="replace")[-5000:])
        raise RuntimeError(label + " failed")

def check_commit(head, parent, path):
    require(git("show", "-s", "--format=%P", head) == parent,
            "Expected a single parent " + parent + " for " + head)
    require(git("diff", "--no-renames", "--name-status", parent, head) == "A\t" + path,
            "Unexpected changes in " + head + " for " + path)
    mode = git("ls-tree", head, "--", path).split("\t", 1)[0].split()
    require(mode[:2] == ["100644", "blob"], "Expected a regular source file at " + path)

def verify_item(kind, path, parent, existing_commit=None):
    destination = results / kind
    destination.mkdir()
    data = (packet / (kind + ".lean")).read_bytes()
    require(digest(data) == request[kind + "_sha256"], "Wrong packet hash for " + path)
    submitted = work / path
    if existing_commit is None:
        submitted.parent.mkdir(exist_ok=True)
        submitted.write_bytes(data)
        git("add", "--sparse", "--", path)
        git("commit", "-qm", f"[problem-Erdos1052.erdos_1052][{session}] checkpoint: check {kind} | remaining sorrys: 0")
    else:
        git("switch", "--quiet", "--detach", existing_commit)
        git("restore", "--ignore-skip-worktree-bits", "--source=HEAD", "--worktree", "--", path)
    head = git("rev-parse", "HEAD")
    check_commit(head, parent, path)
    require(existing_commit is None or head == existing_commit, "Wrong checkout for " + path)
    require(submitted.read_bytes() == data, "The committed submission differs from the packet: " + path)
    (destination / "submitted.lean").write_bytes(submitted.read_bytes())
    capture("checkout", ["python3", "-I", "tools/proof_checkout.py", path], destination)
    capture("lint", ["python3", "-I", "tools/lint.py", path, "data/catalog.json"], destination)
    verdict_path = destination / "verdict.json"
    capture("checker", ["bash", "tools/check.sh", path, str(verdict_path)], destination)
    verdict = json.loads(verdict_path.read_bytes())
    if verdict.get("verdict") != "accepted":
        print(verdict.get("reason"), verdict.get("log", "")[-12000:], flush=True)
        raise ValueError("Official checker rejected " + path)
    expected_name = "OMA.solution" if kind == "proof" else "OMA.R_" + identifier.replace(".", "_") + ".main"
    if kind == "proof":
        expected_target = "OMA.R_" + identifier.replace(".", "_") + ".H1"
    else:
        stem, step = identifier.rsplit(".", 1)[0].rsplit(".", 1)
        expected_target = "OMA.R_" + stem.replace(".", "_") + "." + step
    lint = json.loads((destination / "lint.stdout").read_bytes())
    expected = {"file": path, "ok": True, "kind": "step", "polarity": "proof",
                "type": "step" if kind == "proof" else "reduction",
                "problem": Path(path).stem, "theorem": expected_name, "target": expected_target}
    require(all(lint.get(k) == v for k, v in expected.items()) and
            all(verdict.get(k) == v for k, v in lint.items()) and
            "kernel accepted" in verdict.get("reason", ""),
            "The canonical lint or verdict does not match the submitted statement: " + path)
    if kind == "reduction":
        require(len(verdict["hypotheses"]) == 2, "Wrong number of hypotheses for " + path)
    log = verdict["log"]
    require(not re.search(r"(?m)^.*:\d+:\d+: warning:", log), "Lean emitted a warning for " + path)
    parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
    require(len(parts) >= 2, "Missing canonical axiom audit for " + path)
    audit = " ".join(parts[-1].split())
    match = re.fullmatch(re.escape("'" + expected_name + "'") +
                         r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
    require(match is not None, "Unexpected axiom audit for " + path + ": " + audit)
    axioms = [x.strip() for x in (match[1] or "").split(",") if x.strip()]
    require(len(axioms) == len(set(axioms)) and set(axioms) <= allowed, "Unexpected axiom list for " + path)
    require(submitted.read_bytes() == data, "Submission changed during checking: " + path)
    row = {"kind": kind, "path": path, "commit": head, "parent": parent,
           "sha256": digest(data), "git_blob": git("rev-parse", head + ":" + path),
           "verdict_sha256": digest(verdict_path.read_bytes()), "target": expected_target,
           "theorem": expected_name, "axioms": axioms, "exit": 0}
    print(json.dumps(row), flush=True)
    return row

require(re.fullmatch(r"Erdos1052\.erdos_1052(?:\.R[1-9][0-9]?\.H[1-4])+\.R[1-9][0-9]?", identifier),
        "Invalid registered reduction identifier")
base = request["base"]
fork_head = args.fork_head
require(re.fullmatch(r"[0-9a-f]{40}", base), "Expected a full canonical base SHA")
require(json.loads((work / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == request["formal"],
        "The formal-conjectures pin differs from the canonical catalogue")
existing = [None, None]
if fork_head is None:
    require(git("rev-parse", "HEAD") == base, "Wrong canonical base checkout")
    git("config", "user.name", "Lean checker")
    git("config", "user.email", "checker@example.invalid")
    for key in ("GIT_AUTHOR_DATE", "GIT_COMMITTER_DATE"):
        os.environ[key] = request["commit_time"]
else:
    require(re.fullmatch(r"[0-9a-f]{40}", fork_head), "Expected a full fork commit SHA")
    require(git("rev-parse", "HEAD") in (base, fork_head), "Unexpected initial checker checkout")
    require(git("rev-parse", fork_head + "^{commit}") == fork_head, "Fork commit not available")
    require(not git("status", "--porcelain", "--untracked-files=no"), "Dirty tracked checker worktree")
    first = git("rev-parse", fork_head + "^1")
    existing = [first, fork_head]
    for (kind, path), parent, commit in zip(items, [base, first], existing, strict=True):
        check_commit(commit, parent, path)
        data = (packet / (kind + ".lean")).read_bytes()
        require(digest(data) == request[kind + "_sha256"], "Wrong packet hash for " + path)
        archived_blob = subprocess.check_output(
            ["git", "hash-object", "--stdin"], cwd=work, input=data).decode("ascii").strip()
        require(git("rev-parse", commit + ":" + path) == archived_blob,
                "The fork blob differs from the checked packet: " + path)
summary = {"evidence": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
           "base": request["base"], "formal": request["formal"], "session": session,
           "lean": (results / "lean-version.txt").read_text().strip(), "accepted": []}
if fork_head:
    summary["fork_head"] = fork_head
try:
    for (kind, path), existing_commit in zip(items, existing, strict=True):
        previous = summary["accepted"][-1]["commit"] if summary["accepted"] else base
        entry = verify_item(kind, path, previous, existing_commit)
        summary["accepted"].append(entry)
        (results / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
finally:
    if fork_head and git("rev-parse", "HEAD") != fork_head:
        git("switch", "--quiet", "--detach", fork_head)
