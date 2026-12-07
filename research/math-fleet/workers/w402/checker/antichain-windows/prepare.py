"""Reconstruct the exact bounded-graph proof commit and restore the pinned checker dependencies."""
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path.cwd()
AREA = Path(__file__).resolve().parent
CONTRACT = json.loads((AREA / "inputs.json").read_bytes())
WORK = ROOT / "evidence/research/math-fleet/workers/w402"
RESULT = ROOT / "result"
FORMAL = ROOT / "formal"
LOADER = "research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py"


def git(directory, *args):
    return subprocess.check_output(["git", "-C", str(directory), *args], text=True, encoding="utf-8").strip()


def save(name, data):
    (RESULT / name).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")


def check(command, directory=None):
    subprocess.run(list(map(str, command)), cwd=directory, check=True)


def main():
    RESULT.mkdir(exist_ok=True)
    pool = WORK / "unseeded-pair/memo/positive-subgraphs"
    small = pool / "antichain"
    check(["node", small / "generate.mjs", pool.parent / "adaptive/GraphMemoData.lean", RESULT / "reproduced"])
    fresh = (RESULT / "reproduced/GraphMemoData.lean").read_bytes()
    if fresh != (small / "GraphMemoData.lean").read_bytes():
        raise ValueError("independently reconstructed certificate data differs")
    initial = (pool / "candidate.lean").read_bytes()
    original_data = (pool / "GraphMemoData.lean").read_bytes().removeprefix(b"import Init\n\n").strip()
    new_data = fresh.removeprefix(b"import Init\n\n").strip()
    cursor = b"90170 99141922746244913"
    if initial.count(original_data) != 1 or initial.count(cursor) != 2:
        raise ValueError("unexpected source composition points")
    rebuilt = initial.replace(original_data, new_data).replace(cursor, b"69806 76751483715098673")
    if rebuilt != (small / "candidate.lean").read_bytes():
        raise ValueError("full registered theorem differs after independent assembly")
    frozen = [("harness", os.environ["GITHUB_SHA"]), ("evidence", CONTRACT["worker"]),
              ("canonical", CONTRACT["base"]), ("formal", CONTRACT["formal"]),
              ("native-loader", "4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf")]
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
    if (small / "candidate.lean").read_bytes() != (canonical / leaf["path"]).read_bytes():
        raise ValueError("reconstructed upstream proof differs")
    print(json.dumps({"commit": object_id, "tree": tree, "source": leaf}), flush=True)

    loader_file = ROOT / "native-loader" / LOADER
    raw = loader_file.read_bytes()
    if sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() != "8c0b8fb00eb8392100d37c716d3695d96b1bbb6f":
        raise ValueError("native release loader differs")
    loader = runpy.run_path(str(loader_file))
    loader["TEMP"].mkdir(exist_ok=True)
    lean = loader["toolchain"]()
    os.environ["PATH"] = str(lean.parent) + os.pathsep + os.environ["PATH"]
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if CONTRACT["kernel"] not in version or "version 4.33.1" not in version:
        raise ValueError("unexpected native compiler")
    with (RESULT / "cache.log").open("wb") as log:
        subprocess.run([lean.parent / "lake.exe", "exe", "cache", "get"], cwd=FORMAL,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    pins = json.loads((FORMAL / "lake-manifest.json").read_bytes())["packages"]
    for pkg in pins:
        if pkg["type"] == "git" and git(FORMAL / ".lake/packages" / pkg["name"], "rev-parse", "HEAD") != pkg["rev"]:
            raise ValueError("unexpected locked checkout for " + pkg["name"])
    if git(FORMAL / ".lake/packages/mathlib", "rev-parse", "HEAD") != CONTRACT["mathlib"]:
        raise ValueError("unexpected Mathlib revision")
    save("platform.json", {"lean":version, "lean_sha256":sha256(lean.read_bytes()).hexdigest(),
         "archive":loader["ASSET"], "formal":CONTRACT["formal"], "mathlib":CONTRACT["mathlib"],
         "locked_packages":{p["name"]:p["rev"] for p in pins if p["type"]=="git"}})
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8", newline="\n") as env:
        env.write("W402_LEAN_BIN="+str(lean.parent)+"\n")
    print(version, flush=True)


if __name__ == "__main__":
    main()
