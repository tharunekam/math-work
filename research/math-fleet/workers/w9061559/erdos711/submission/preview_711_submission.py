"""Check an official artifact and preview its one-file Git diff without publishing."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile


TARGET_PATH = "reductions/Erdos711.erdos_711.parts.i.R3.H2.R1.lean"
PARENT_PATH = "reductions/Erdos711.erdos_711.parts.i.R3.lean"
STEP_PROOF = "proofs/Erdos711.erdos_711.parts.i.R3.H2.lean"
DECLARATION = "OMA.R_Erdos711_erdos_711_parts_i_R3.H2"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def git(repo, *args, env=None, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], env=env, input=data)


def preview(repo, source, evidence, base):
    raw = source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    candidate = evidence / Path(TARGET_PATH).name
    check(raw == candidate.read_bytes(), "The archived source differs from the proposed source.")
    check(digest == (evidence / "source.sha256").read_text().split()[0], "SHA-256 mismatch.")
    blob = git(repo, "hash-object", "--stdin", data=raw).decode().strip()
    check(blob == (evidence / "source-blob.txt").read_text().strip(), "Source Git blob mismatch.")
    verdict = json.loads((evidence / "verdict.json").read_text())
    check(verdict.get("ok") is True and verdict.get("verdict") == "accepted", "Missing accepted stock verdict.")
    check(verdict.get("file") == TARGET_PATH and verdict.get("target") == DECLARATION, "Unexpected verdict target.")
    log = verdict.get("log", "")
    groups = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", log)
    check(bool(groups) or "does not depend on any axioms" in log, "Missing kernel axiom report.")
    for group in groups:
        check({a.strip() for a in group.split(",") if a.strip()} <= AXIOMS, "Unexpected axiom.")
    lint = json.loads((evidence / "lint.json").read_text())
    check(lint.get("ok") is True and lint.get("theorem") == "OMA.R_Erdos711_erdos_711_parts_i_R3_H2_R1.main", "Incorrect lint theorem.")
    checked_base = (evidence / "canonical.txt").read_text().strip()
    preview_base = git(repo, "rev-parse", "--verify", (base or checked_base) + "^{commit}").decode().strip()
    check(not git(repo, "ls-tree", preview_base, "--", TARGET_PATH, STEP_PROOF), "This base already has the child reduction or its parent proof.")
    parent = git(repo, "rev-parse", preview_base + ":" + PARENT_PATH).decode().strip()
    check(parent == (evidence / "parent-blob.txt").read_text().strip(), "The canonical parent differs from the checked parent.")
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        obj = tmp / "objects"
        obj.mkdir()
        git_objects = git(repo, "rev-parse", "--path-format=absolute", "--git-path", "objects").decode().strip()
        env = dict(os.environ, GIT_INDEX_FILE=str(tmp / "index"), GIT_OBJECT_DIRECTORY=str(obj), GIT_ALTERNATE_OBJECT_DIRECTORIES=git_objects)
        git(repo, "read-tree", preview_base, env=env)
        git(repo, "hash-object", "-w", "--stdin", env=env, data=raw)
        git(repo, "update-index", "--add", "--cacheinfo", "100644," + blob + "," + TARGET_PATH, env=env)
        diff = git(repo, "diff", "--cached", "--name-status", preview_base, env=env).decode().strip()
        check(diff == "A\t" + TARGET_PATH, "Expected exactly one file addition.")
        tree = git(repo, "write-tree", env=env).decode().strip()
    return {"source_sha256": digest, "source_blob": blob, "checked_base": checked_base, "preview_base": preview_base,
            "canonical_parent_blob": parent, "proposed_tree": tree, "change": diff, "stock_verdict": "accepted"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True, help="Existing canonical Git checkout")
    parser.add_argument("--source", type=Path, required=True, help="Exact candidate file on the research branch")
    parser.add_argument("--evidence", type=Path, required=True, help="Extracted stock-check workflow artifact")
    parser.add_argument("--base", help="Optional Git commit to preview; defaults to the exact checked canonical commit")
    args = parser.parse_args()
    print(json.dumps(preview(args.repo, args.source, args.evidence, args.base), indent=2))
