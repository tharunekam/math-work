#!/usr/bin/env python3
"""Recover the already-repaired #220573 with a real non-force Git push if its upstream pull ref is stale."""

import argparse
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
FORK = "https://github.com/tharunekam/open-math-agents.git"
BRANCH = "research/a154258-prime-square-tail-w47"
PULL_REF = "refs/pull/220573/head"
FORK_REF = "refs/heads/" + BRANCH
ORIGINAL = "86e9f04e5a0c3f641c21a162e0dff4abc65cd71d"
REPAIRED = "459227542fcd2cd9451f40746641c289a05c4417"
PREVIOUS_BASE = "0c59f8e9362fe84c8bbad7ec46b23a948bc42636"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
BSD = "proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.H2.lean"
FIB = "reductions/oeis-a154258.R1.H2.R1.H2.R1.lean"
BLOBS = {BSD: "986a25b34bac686eb721ba8d58cfa74c86b5d770",
         FIB: "477cf6600da046c1543d55c1a7f18badc7afef40"}
PREREQUISITES = {
    "reductions/WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R2.lean": "435790825047c77a99d4b1b522365f95e9d72a14",
    "reductions/oeis-a154258.R1.H2.R1.lean": "58daf040185775983d8819a83e361e19bf17a72e",
}
INCUMBENT = "063e48924a3f241d5891c1a92fdded2b2efef077"
TARGETS = {BSD: "OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R2.H2",
           FIB: "OMA.R_oeis_a154258_R1_H2_R1.H2"}


def output(args, **kwargs):
    return subprocess.check_output(args, text=True, **kwargs).strip()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def remote(repo, ref):
    fields = output(["git", "ls-remote", "--exit-code", repo, ref]).split()
    require(len(fields) == 2 and fields[1] == ref, "ambiguous remote ref " + ref)
    return fields[0]


def status():
    pr = json.loads(output(["gh", "api", "repos/lefttosolve2/open-math-agents/pulls/220573"]))
    require(pr["state"] == "open" and pr["head"]["repo"]["id"] == 1476488944
            and pr["base"]["repo"]["id"] == 1471973920 and pr["base"]["ref"] == "main"
            and pr["head"]["ref"] == BRANCH, "upstream PR, source branch, or network changed")
    return {"fork": remote(FORK, FORK_REF), "pull": remote(UPSTREAM, PULL_REF),
            "api": pr["head"]["sha"], "main": remote(UPSTREAM, "refs/heads/main")}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout", type=Path, help="existing full upstream/fork Git checkout")
    ap.add_argument("formal", type=Path, help="pinned Formal Conjectures checkout with its Mathlib cache")
    ap.add_argument("receipts", type=Path, help="directory for a new timestamped receipt folder")
    args = ap.parse_args()
    checkout, formal = args.checkout.resolve(), args.formal.resolve()
    git = lambda *parts, **kw: output(["git", "-C", str(checkout), *parts], **kw)
    name = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    records = args.receipts.resolve() / ("pr220573-" + name)
    records.mkdir(parents=True)
    initial = status()
    (records / "initial.json").write_text(json.dumps(initial, indent=2) + "\n")
    print(json.dumps(initial), flush=True)
    if initial["fork"] == initial["pull"]:
        require(initial["fork"] == REPAIRED, "a different common head is present; inspect its mathematical files")
        print("The native upstream pull ref already names the fork tip. No push was required.")
        return
    require(initial["fork"] == REPAIRED and initial["pull"] == ORIGINAL and initial["api"] == ORIGINAL,
            "a different writer or a partial sync is visible; preserve it for inspection")
    base = initial["main"]
    require(base != PREVIOUS_BASE, "no genuine new canonical base to integrate")
    require(output(["git", "-C", str(formal), "rev-parse", "HEAD"]) == FORMAL, "wrong Formal Conjectures")
    require(output(["git", "-C", str(formal / ".lake/packages/mathlib"), "rev-parse", "HEAD"]) == MATHLIB,
            "wrong Mathlib revision")
    version = output(["lean", "--version"], cwd=formal)
    require("4.33.1" in version and "819816b2e0a3" in version, "wrong Lean compiler")
    (records / "lean-version.txt").write_text(version + "\n")
    git("fetch", "--no-tags", UPSTREAM, base)
    git("fetch", "--no-tags", FORK, FORK_REF)
    require(git("rev-parse", "FETCH_HEAD") == REPAIRED, "fork changed during fetch")
    git("merge-base", "--is-ancestor", PREVIOUS_BASE, base)
    require(git("rev-parse", base + ":" + BSD) == INCUMBENT, "a different weak-BSD incumbent landed")
    require(not git("ls-tree", base, "--", FIB), "the reduction was already registered")
    for path, blob in PREREQUISITES.items():
        require(git("rev-parse", base + ":" + path) == blob, "registered dependency changed: " + path)
    with tempfile.TemporaryDirectory(prefix="oma-pr220573-") as directory:
        tmp = Path(directory)
        env = dict(os.environ, GIT_INDEX_FILE=str(tmp / "index"))
        git("read-tree", base, env=env)
        for path, blob in BLOBS.items():
            require(git("rev-parse", REPAIRED + ":" + path) == blob, "verified fork source changed")
            git("update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
        tree = git("write-tree", env=env)
        commit = git("commit-tree", tree, "-p", REPAIRED, "-p", base, "-m",
                     "Merge current main into batch 220573 and recheck both original Lean files")
        require(git("diff", "--name-status", "--no-renames", base, commit).splitlines()
                == ["M\t" + BSD, "A\t" + FIB], "unexpected files in proposed upstream diff")
        sandbox = tmp / "checked-worktree"
        git("worktree", "add", "--quiet", "--detach", "--no-checkout", str(sandbox), commit)
        try:
            patterns = "\n".join(["/tools/", "/data/", "/" + BSD, "/reductions/WeierstrassCurve.Affine.Rat.weakBSD*.lean",
                                  "/reductions/oeis-a154258*.lean", "/statements/WeierstrassCurve.Affine.Rat.weakBSD.lean",
                                  "/statements/oeis-a154258.lean"]) + "\n"
            output(["git", "-C", str(sandbox), "sparse-checkout", "set", "--no-cone", "--stdin"], input=patterns)
            output(["git", "-C", str(sandbox), "checkout", "--quiet", "--detach", commit])
            incumbent = tmp / "incumbent.lean"
            incumbent.write_bytes(subprocess.check_output(["git", "-C", str(checkout), "cat-file", "blob", INCUMBENT]))
            length = output(["python3", "-I", "tools/prooflen.py", str(incumbent), BSD], cwd=sandbox)
            require(length == "shorter 12613 31581", "upstream's proof length admission changed")
            (records / "proof-length.txt").write_text(length + "\n")
            for path, label in [(FIB, "fibonacci"), (BSD, "weak-bsd")]:
                outer = records / label
                outer.mkdir()
                verdict = outer / "verdict.json"
                command = ["bash", "tools/check.sh", path, str(verdict)]
                (outer / "command.json").write_text(json.dumps(command) + "\n")
                with (outer / "checker.log").open("wb") as log:
                    proc = subprocess.run(command, cwd=sandbox, stdout=log, stderr=subprocess.STDOUT,
                                          env=dict(os.environ, OMA_FC=str(formal), OMA_CHECK_GIT_SOURCE="1"))
                (outer / "exit.txt").write_text(str(proc.returncode) + "\n")
                require(proc.returncode == 0, label + " checker failed")
                data = json.loads(verdict.read_text())
                require(data["verdict"] == "accepted" and data["ok"] and data["errors"] == []
                        and data["file"] == path and data["target"] == TARGETS[path], label + " verdict mismatch")
        finally:
            git("worktree", "remove", "--force", str(sandbox))
    checked = {"commit": commit, "tree": tree, "parents": [REPAIRED, base], "sources": BLOBS}
    (records / "checked.json").write_text(json.dumps(checked, indent=2) + "\n")
    final = status()
    if final["pull"] == final["fork"]:
        require(final["fork"] == REPAIRED, "another writer synchronized a different commit")
        print("The original repair synchronized during native verification. No additional commit was pushed.")
        return
    require(final["fork"] == REPAIRED and final["pull"] == ORIGINAL and final["api"] == ORIGINAL,
            "branch state changed during native verification")
    if final["main"] != base:
        git("fetch", "--no-tags", UPSTREAM, final["main"])
        git("merge-base", "--is-ancestor", base, final["main"])
        relevant = [BSD, FIB, *PREREQUISITES, "tools/check.sh", "tools/lint.py", "tools/prooflen.py"]
        require(not git("diff", "--name-only", base, final["main"], "--", *relevant),
                "the checked paths, prerequisites or checker changed during replay")
    # A concurrent branch movement cannot be overwritten by a normal non-force push.
    git("push", FORK, commit + ":" + FORK_REF)
    require(remote(FORK, FORK_REF) == commit, "new native push did not read back at its fork ref")
    for attempt in range(12):
        published = status()
        (records / "published.json").write_text(json.dumps(published, indent=2) + "\n")
        if published["pull"] == commit and published["api"] == commit:
            print(json.dumps({"existing_pr": 220573, "verified_and_synchronized": commit}))
            return
        if attempt < 11:
            time.sleep(10)
    print(json.dumps({"existing_pr": 220573, "fork_confirmed": commit, "last_observed": published}))


if __name__ == "__main__":
    main()
