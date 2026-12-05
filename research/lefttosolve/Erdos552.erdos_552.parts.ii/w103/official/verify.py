"""Verify the W103 reduction and, when present, its co-submitted H1 proof."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

BASE = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
EVIDENCE = BASE / "evidence"
CANONICAL = BASE / "canonical"
RESULTS = BASE / "results"
PACKET = Path(os.environ["PACKET"])
TARGET = "Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1"
REDUCTION = Path("reductions", TARGET + ".lean")
CHILD = Path("proofs", TARGET + ".H1.lean")


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *map(str, args)])


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")


def require(test, message):
    if not test:
        raise ValueError(message)


def run_logged(command, stem):
    with stem.with_suffix(".stdout").open("wb") as out, stem.with_suffix(".stderr").open("wb") as err:
        process = subprocess.run(command, cwd=CANONICAL, stdout=out, stderr=err)
    write_json(stem.with_suffix(".command.json"),
               {"cwd": str(CANONICAL), "argv": command, "exit_code": process.returncode})
    return process.returncode


def stage():
    RESULTS.mkdir(exist_ok=True)
    source = os.environ["GITHUB_SHA"]
    upstream = os.environ["CANONICAL"]
    require(git(EVIDENCE, "rev-parse", "HEAD").decode().strip() == source, "Evidence ref mismatch")
    require(git(CANONICAL, "rev-parse", "HEAD").decode().strip() == upstream, "Checker ref mismatch")
    require(json.loads((CANONICAL / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"]
            == os.environ["FORMAL"], "Catalog revision mismatch")
    public_files = sorted(git(EVIDENCE, "ls-tree", "-r", "--name-only", source, "--",
                              PACKET / "reductions", PACKET / "proofs").decode().splitlines())
    paths = [REDUCTION]
    if str(PACKET / CHILD) in public_files:
        paths.append(CHILD)
    require(public_files == sorted(str(PACKET / p) for p in paths), "Missing or unexpected submission files")
    record = {"source_repository": os.environ["GITHUB_REPOSITORY"], "source_commit": source,
              "canonical_base": upstream, "formal_conjectures": os.environ["FORMAL"],
              "mathlib": os.environ["MATHLIB"], "inputs": [],
              "checker_sha256": sha256((CANONICAL / "tools/check.sh").read_bytes()),
              "lint_sha256": sha256((CANONICAL / "tools/lint.py").read_bytes())}
    record["trusted_subtrees"] = {part: git(CANONICAL, "rev-parse", upstream + ":" + part).decode().strip()
                                  for part in ("tools", "data")}
    for path in paths:
        require(not git(CANONICAL, "ls-tree", upstream, "--", path), f"Path already on pinned main: {path}")
        blob = git(EVIDENCE, "rev-parse", f"{source}:{PACKET / path}").decode().strip()
        data = git(EVIDENCE, "cat-file", "blob", blob)
        target = CANONICAL / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        copy = RESULTS / "submitted" / path
        copy.parent.mkdir(parents=True, exist_ok=True)
        copy.write_bytes(data)
        git(CANONICAL, "add", "--sparse", "--", path)
        record["inputs"].append({"path": str(path), "source_path": str(PACKET / path),
                                 "git_blob": blob, "sha256": sha256(data), "bytes": len(data)})
    # The child sees its prerequisite in the same clean Git tree used by --git staging.
    git(CANONICAL, "-c", "user.name=W103 verification",
        "-c", "user.email=verification@users.noreply.github.com",
        "commit", "-qm", "Stage exact W103 submission bytes for official checking")
    record["staged_commit"] = git(CANONICAL, "rev-parse", "HEAD").decode().strip()
    record["staged_tree"] = git(CANONICAL, "rev-parse", "HEAD^{tree}").decode().strip()
    changes = git(CANONICAL, "diff", "--name-status", upstream, "HEAD").decode().splitlines()
    require(sorted(changes) == sorted("A\t" + str(p) for p in paths), "Unexpected staged diff")
    record["diff"] = changes
    ancestors = [f"reductions/Erdos552.erdos_552.parts.ii{suffix}.lean" for suffix in (".R2", ".R2.H2.R1")]
    record["upstream_prerequisites"] = {
        p: git(CANONICAL, "rev-parse", f"{upstream}:{p}").decode().strip() for p in ancestors}
    write_json(RESULTS / "inputs.json", record)
    for item in record["inputs"]:
        result_dir = RESULTS / Path(item["path"]).stem
        result_dir.mkdir(exist_ok=True)
        rc = run_logged(["python3", "-I", "tools/lint.py", item["path"], "data/catalog.json"], result_dir / "lint")
        require(rc == 0, f"Official lint rejected {item['path']}; see {result_dir}/lint.stdout")


def check():
    record = json.loads((RESULTS / "inputs.json").read_text())
    for item in record["inputs"]:
        path = Path(item["path"])
        require(sha256((CANONICAL / path).read_bytes()) == item["sha256"], f"Changed input: {path}")
        result_dir = RESULTS / path.stem
        verdict = result_dir / "verdict.json"
        rc = run_logged(["bash", "tools/check.sh", str(path), str(verdict)], result_dir / "check")
        require(rc == 0 and verdict.is_file(), f"Official checker exit {rc} for {path}")
        result = json.loads(verdict.read_bytes())
        require(result.get("file") == str(path) and result.get("verdict") == "accepted",
                f"Official checker verdict for {path}: {result.get('verdict')}")
        require(sha256((CANONICAL / path).read_bytes()) == item["sha256"], f"Changed output bytes: {path}")
    write_json(RESULTS / "accepted.json", {"submitted": [v["path"] for v in record["inputs"]],
                                           "source_commit": record["source_commit"],
                                           "canonical_base": record["canonical_base"]})


if __name__ == "__main__":
    {"stage": stage, "check": check}[sys.argv[1]]()
