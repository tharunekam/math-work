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
    check(["node", WORK / "longest-path/complete/stream/numeric/cache/fixed/accelerated/build.mjs", RESULT / "reproduction"])
    check(["node", WORK / "longest-path/complete/stream/numeric/cache/fixed/accelerated/replay.mjs"])
    reconstructed = (RESULT / "reproduction/Accelerated.lean").read_bytes()
    if reconstructed != (WORK / CONTRACT["files"]["Root"]["source"]).read_bytes():
        raise ValueError("independently regenerated source differs")
    mark = b"namespace W402.LongestPath.Fixed.P03"
    prefix = reconstructed.split(mark, 1)[0]
    assert reconstructed.count(mark) == 1
    ls = prefix.splitlines(keepends=True)
    assert ls[0].startswith(b"import OMAReductions.")
    diagnostic = b"".join(ls[1:]) + b"\n"
    for name in ["W402.LongestPath.PackedBoard.rowBits_mem", "W402.LongestPath.PackedBoard.embedding_of_positive",
                 "W402.LongestPath.PackedBoard.real_included", "W402.EndpointMasks.sweepRowsAll_eq",
                 "W402.LongestPath.PackedBoard.fastChildren_eq", "W402.LongestPath.Fixed.not_real_of_visit",
                 "W402.LongestPath.Fixed.bounded_two_defects_of_wire"]:
        diagnostic += ("#print axioms " + name + "\n").encode()
    (RESULT / "PackedHelpers.lean").write_bytes(diagnostic)
    frozen = [("harness", os.environ["GITHUB_SHA"]), ("evidence", CONTRACT["worker"]),
              ("canonical", CONTRACT["base"]), ("formal", CONTRACT["formal"])]
    for checkout, expected in frozen:
        if git(ROOT / checkout, "rev-parse", "HEAD") != expected:
            raise ValueError("unexpected revision in " + checkout)
    canonical = ROOT / "canonical"
    for row in CONTRACT["canonical_inputs"]:
        if git(canonical, "rev-parse", "HEAD:" + row["path"]) != row["blob"]:
            raise ValueError("canonical prerequisite differs: " + row["path"])
    members = list(CONTRACT["files"].values())
    paths = [row["path"] for row in members]
    keys = ["Root"]
    target = keys[-1]
    if len(set(paths)) != len(keys) or list(CONTRACT["files"]) != keys:
        raise ValueError("unexpected scoped prerequisite chain")
    for row in members:
        path = row["path"]
        found = git(canonical, "ls-tree", "HEAD", "--", path)
        if found and (path == CONTRACT["files"][target]["path"] or row["blob"] not in found):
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
        print("ORIGINAL_LINT "+json.dumps(data,ensure_ascii=True),flush=True)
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
    if CONTRACT["files"][target]["path"] not in changed or not changed.issubset(paths):
        raise ValueError("unexpected submission paths")
    for row in members:
        if git(canonical, "rev-parse", "HEAD:" + row["path"]) != row["blob"]:
            raise ValueError("clean tree source differs: " + row["path"])
    save("clean-tree.json", CONTRACT | {"commit":object_id, "tree":tree})
    leaf = CONTRACT["files"]["Root"]
    if (WORK / CONTRACT["files"]["Root"]["source"]).read_bytes() != (canonical / leaf["path"]).read_bytes():
        raise ValueError("reconstructed upstream proof differs")
    print(json.dumps({"commit": object_id, "tree": tree, "source": leaf}), flush=True)


if __name__ == "__main__":
    main()
