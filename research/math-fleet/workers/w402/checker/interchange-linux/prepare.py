"""Reproduce the complete case, lint its exact registered path, and create its single-file commit."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path.cwd()
WORKER = ROOT / os.environ["WORKER"]
AREA = WORKER / "publication/interchange"
CANONICAL = ROOT / "canonical"
RESULT = ROOT / "result"
PACKET = ROOT / "packet"
MANIFEST = json.loads((AREA / "manifest.json").read_bytes())


def git(*arguments):
    return subprocess.check_output(["git", *arguments], cwd=CANONICAL).decode().strip()


def run(*arguments, cwd=None, env=None):
    subprocess.run(list(map(str, arguments)), check=True, cwd=cwd, env=env)


def main():
    RESULT.mkdir(exist_ok=True)
    run("python3", "-I", AREA / "assemble.py", RESULT / "reproduced.lean")
    if (RESULT / "reproduced.lean").read_bytes() != (AREA / "candidate.lean").read_bytes():
        raise ValueError("the committed source and reassembled proof differ")
    run("node", WORKER / "unseeded-pair/memo/interchange/verify.mjs")
    base = git("rev-parse", "HEAD")
    if base != os.environ["CANONICAL"]:
        raise ValueError("wrong canonical commit")
    prereqs = {MANIFEST["parent_path"]: MANIFEST["parent_blob"],
               "tools/check.sh": os.environ["W402_CHECKER_BLOB"],
               "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61"}
    for path, blob in prereqs.items():
        if git("rev-parse", "HEAD:" + path) != blob:
            raise ValueError("upstream input changed: " + path)
    target = MANIFEST["registered_path"]
    if git("ls-tree", "HEAD", "--", target):
        raise ValueError("registered path is occupied on the frozen clean base")
    raw = (AREA / "candidate.lean").read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if digest != MANIFEST["sha256"] or len(raw) != MANIFEST["source_bytes"] or len(raw) > 524288:
        raise ValueError("reassembled candidate identity or size changed")
    for directory in [CANONICAL, PACKET / "files"]:
        path = directory / target
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    (PACKET / "files/reductions").mkdir(exist_ok=True)
    (PACKET / "sha256.txt").write_text(digest + "  " + target + "\n")
    (PACKET / "whole.txt").write_text(target + "\n")
    lint = subprocess.run(["python3", "-I", "tools/lint.py", target, "data/catalog.json"],
                          cwd=CANONICAL, capture_output=True)
    (RESULT / "lint.stdout").write_bytes(lint.stdout)
    (RESULT / "lint.stderr").write_bytes(lint.stderr)
    verdict = json.loads(lint.stdout)
    if lint.returncode or verdict.get("ok") is not True or verdict["file"] != target:
        raise ValueError("canonical source lint failed")
    git("add", "--sparse", "--", target)
    tree = git("write-tree")
    stamp = "1796630400 +0000"
    identities = {role+"_"+field: value for role in ("GIT_AUTHOR", "GIT_COMMITTER")
                  for field, value in (("NAME","Math Fleet W402"),("EMAIL","math-fleet@users.noreply.github.com"),("DATE",stamp))}
    commit = subprocess.check_output(["git", "commit-tree", tree, "-p", base, "-m",
        "[batch] Erdos 64 bounded graphs with two marked degree exceptions"],
        cwd=CANONICAL, env={**os.environ, **identities}).decode().strip()
    git("reset", "-q", "--soft", commit)
    git("diff", "--exit-code", "HEAD")
    if git("diff", "--name-status", base, commit) != "A\t" + target:
        raise ValueError("unexpected path in the clean submission tree")
    identity = {"base":base, "commit":commit, "tree":tree, "path":target,
        "blob":git("rev-parse", "HEAD:"+target),"sha256":digest, "bytes":len(raw),
        "worker":os.environ["GITHUB_SHA"],"prerequisites":prereqs}
    (RESULT / "clean-commit.json").write_text(json.dumps(identity, indent=2) + "\n")
    with open(os.environ["GITHUB_ENV"], "a") as env_file:
        print("W402_CHECKED_COMMIT=" + commit, file=env_file)


if __name__ == "__main__":
    main()
