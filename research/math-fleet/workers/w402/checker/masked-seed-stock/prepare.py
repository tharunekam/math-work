"""Reconstruct the exact bounded-graph proof commit and restore the pinned checker dependencies."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
AREA = Path(__file__).resolve().parent
CONTRACT = json.loads((AREA / "inputs.json").read_bytes())
WORK = ROOT / "evidence/research/math-fleet/workers/w402"
RESULT = ROOT / "result"
FORMAL = ROOT / "formal"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True, encoding="utf-8").strip()


def save(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")


def check(command, directory=None):
    subprocess.run(list(map(str, command)), cwd=directory, check=True)


def main():
    RESULT.mkdir(exist_ok=True)
    check([sys.executable,"-I",WORK/"seeded-d4/masked/assemble.py",RESULT/"reproduced.lean"])
    check(["node",WORK/"seeded-d4/masked/replay.mjs"])
    for checkout, expected in [("harness", os.environ["GITHUB_SHA"]), ("evidence", CONTRACT["worker"]),
            ("canonical", CONTRACT["base"]), ("formal", CONTRACT["formal"]),
            ]:
        if git(ROOT / checkout, "rev-parse", "HEAD") != expected:
            raise ValueError("unexpected commit for " + checkout)
    canonical = ROOT / "canonical"
    for row in CONTRACT["canonical_inputs"]:
        if git(canonical, "rev-parse", "HEAD:" + row["path"]) != row["blob"]:
            raise ValueError("canonical prerequisite differs: " + row["path"])
    members = list(CONTRACT["files"].values())
    paths = [row["path"] for row in members]
    if len(set(paths)) != 5 or list(CONTRACT["files"]) != ["SignedDistance", "D4", "FirstPartition", "Parent", "Leaf"]:
        raise ValueError("unexpected scoped prerequisite chain")
    for row in members:
        path = row["path"]
        found = git(canonical, "ls-tree", "HEAD", "--", path)
        if found and (path == CONTRACT["files"]["Leaf"]["path"] or row["blob"] not in found):
            raise ValueError("conflicting occupied canonical path: " + path)
        raw = (WORK / row["source"]).read_bytes()
        if (sha256(raw).hexdigest() != row["sha256"] or len(raw) != row.get("bytes", len(raw)) or len(raw) > 524288
                or sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() != row["blob"]):
            raise ValueError("source bytes differ for " + path)
        for dest in (canonical / path, RESULT / "sources" / path):
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
    for label, row in CONTRACT["files"].items():
        cmd = [sys.executable, "-X", "utf8", "-I", "tools/lint.py", row["path"], "data/catalog.json"]
        actual = subprocess.run(cmd, cwd=canonical, capture_output=True)
        (RESULT / (label + "-lint.json")).write_bytes(actual.stdout)
        (RESULT / (label + "-lint.stderr")).write_bytes(actual.stderr)
        data = json.loads(actual.stdout)
        if actual.returncode or data.get("ok") is not True or data.get("file") != row["path"]:
            raise ValueError("canonical lint rejected " + row["path"])
    check(["git", "add", "--sparse", "--", *paths], canonical)
    tree = git(canonical, "write-tree")
    msg = (CONTRACT["message"] + "\n").encode("utf-8")
    stamp = str(CONTRACT["epoch"]) + " +0000"
    identities = {role + "_" + key: value for role in ("GIT_AUTHOR", "GIT_COMMITTER")
                  for key, value in (("NAME", "Math Fleet W402"), ("EMAIL", "math-fleet@users.noreply.github.com"), ("DATE", stamp))}
    object_id = subprocess.check_output(["git", "commit-tree", tree, "-p", CONTRACT["base"], "-F", "-"],
                                         input=msg, cwd=canonical, env={**os.environ, **identities}).decode().strip()
    check(["git", "reset", "-q", "--soft", object_id], canonical)
    check(["git", "diff", "--exit-code", "HEAD"], canonical)
    changed = set(git(canonical, "diff", "--name-only", CONTRACT["base"], object_id).splitlines())
    if CONTRACT["files"]["Leaf"]["path"] not in changed or not changed.issubset(paths):
        raise ValueError("unexpected submission paths")
    for row in members:
        if git(canonical, "rev-parse", "HEAD:" + row["path"]) != row["blob"]:
            raise ValueError("clean tree source differs: " + row["path"])
    save("clean-tree.json", CONTRACT | {"commit":object_id, "tree":tree})
    packet = ROOT / "packet"
    for row in members:
        dest = packet / "files" / row["path"]
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes((canonical / row["path"]).read_bytes())
    (packet/"sha256.txt").write_text("".join(row["sha256"]+"  "+row["path"]+"\n" for row in members))
    (packet/"leaf.txt").write_text(CONTRACT["files"]["Leaf"]["path"]+"\n")
    with Path(os.environ["GITHUB_ENV"]).open("a") as target:
        print("W402_CHECKED_COMMIT="+object_id,file=target)

if __name__=="__main__":
    main()
