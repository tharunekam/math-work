"""Check one registered reduction and its companion proof in dependency order."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

work = Path("checker").resolve()
packet = Path("research/verification/erdos1052/odd-multiplier-reduction").resolve()
results = Path("results").resolve()
results.mkdir(exist_ok=True)
request = json.loads((packet / "request.json").read_text())
session = request["session"]
identifier = request["reduction_id"]
allowed = {"propext", "Classical.choice", "Quot.sound"}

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

def verify_item(kind, path, parent):
    destination = results / kind
    destination.mkdir()
    data = (packet / (kind + ".lean")).read_bytes()
    assert digest(data) == request[kind + "_sha256"]
    submitted = work / path
    submitted.parent.mkdir(exist_ok=True)
    submitted.write_bytes(data)
    (destination / "submitted.lean").write_bytes(data)
    git("add", "--sparse", "--", path)
    git("commit", "-qm", f"[problem-Erdos1052.erdos_1052][{session}] checkpoint: check {kind} | remaining sorrys: 0")
    head = git("rev-parse", "HEAD")
    assert git("rev-parse", "HEAD^") == parent
    assert git("diff", "--no-renames", "--name-status", parent, head) == "A\t" + path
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
    assert verdict.get("ok") and verdict["theorem"] == expected_name and verdict["target"] == expected_target
    if kind == "reduction":
        assert len(verdict["hypotheses"]) == 2
    log = verdict["log"]
    assert not re.search(r"(?m)^.*:\d+:\d+: warning:", log)
    parts = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
    assert len(parts) >= 2
    audit = " ".join(parts[-1].split())
    match = re.fullmatch(re.escape("'" + expected_name + "'") +
                         r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", audit)
    assert match, audit
    axioms = [x.strip() for x in (match[1] or "").split(",") if x.strip()]
    assert set(axioms) <= allowed
    assert digest(submitted.read_bytes()) == digest(data)
    row = {"kind": kind, "path": path, "commit": head, "parent": parent,
           "sha256": digest(data), "git_blob": git("rev-parse", head + ":" + path),
           "verdict_sha256": digest(verdict_path.read_bytes()), "target": expected_target,
           "theorem": expected_name, "axioms": axioms, "exit": 0}
    print(json.dumps(row), flush=True)
    return row

assert git("rev-parse", "HEAD") == request["base"]
assert json.loads((work / "data/catalog.json").read_text())["meta"]["upstreamCommit"] == request["formal"]
git("config", "user.name", "Lean checker")
git("config", "user.email", "checker@example.invalid")
for key in ("GIT_AUTHOR_DATE", "GIT_COMMITTER_DATE"):
    os.environ[key] = request["commit_time"]
summary = {"evidence": os.environ["GITHUB_SHA"], "run": os.environ["GITHUB_RUN_ID"],
           "base": request["base"], "formal": request["formal"], "session": session,
           "lean": (results / "lean-version.txt").read_text().strip(), "accepted": []}
for kind, path in (("reduction", "reductions/" + identifier + ".lean"), ("proof", "proofs/" + identifier + ".H1.lean")):
    previous = summary["accepted"][-1]["commit"] if summary["accepted"] else request["base"]
    entry = verify_item(kind, path, previous)
    summary["accepted"].append(entry)
    (results / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")
