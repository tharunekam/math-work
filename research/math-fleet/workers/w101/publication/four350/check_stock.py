"""Check the two exact W101 files with the unchanged canonical batch sandbox."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

SOURCE_ROOT = "research/math-fleet/workers/w101/publication/four350"


def git(repo, *args):
    return subprocess.run(
        ["git", *args], cwd=repo, check=True, capture_output=True, text=True
    ).stdout.strip()


def write_json(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def git_blob(data):
    header = ("blob " + str(len(data)) + "\0").encode()
    return hashlib.sha1(header + data).hexdigest()


def stage(workspace):
    canonical = workspace / "canonical"
    worker = workspace / "work"
    source = worker / SOURCE_ROOT
    results = workspace / "results"
    results.mkdir(exist_ok=True)
    plan = json.loads((source / "source-plan.json").read_text())
    if git(canonical, "rev-parse", "HEAD") != plan["canonicalBase"]:
        raise ValueError("canonical base mismatch")
    if git(workspace / "formal", "rev-parse", "HEAD") != plan["formalConjectures"]:
        raise ValueError("Formal Conjectures revision mismatch")
    if git(worker, "rev-parse", "HEAD") != os.environ["SOURCE_COMMIT"]:
        raise ValueError("worker source commit mismatch")
    catalog = json.loads((canonical / "data/catalog.json").read_text())
    if catalog["meta"]["upstreamCommit"] != plan["formalConjectures"]:
        raise ValueError("canonical catalog pin mismatch")
    prerequisites = []
    for row in plan["canonicalPrerequisites"]:
        data = (canonical / row["path"]).read_bytes()
        expected = git(canonical, "rev-parse", "HEAD:" + row["path"])
        if git_blob(data) != expected or expected != row["gitBlob"]:
            raise ValueError("canonical prerequisite mismatch")
        prerequisites.append(row)
    for path, expected in plan["checkerBlobs"].items():
        if git_blob((canonical / path).read_bytes()) != expected:
            raise ValueError("canonical checker changed")
    write_json(results / "source-plan.json", plan)
    write_json(results / "canonical-prerequisites.json", prerequisites)
    (results / "checker-tree.txt").write_text(git(canonical, "ls-tree", "-r", "HEAD", "--", "tools") + "\n")
    git(canonical, "config", "user.name", "math-fleet Lean checker")
    git(canonical, "config", "user.email", "github-actions[bot]@users.noreply.github.com")
    inventory = []
    for row in plan["files"]:
        path = row["path"]
        data = (source / path).read_bytes()
        if (git_blob(data), hashlib.sha256(data).hexdigest(), len(data)) != (
            row["gitBlob"], row["sha256"], row["bytes"]
        ):
            raise ValueError("worker source bytes mismatch")
        git(canonical, "sparse-checkout", "add", "/" + path)
        destination = canonical / path
        if destination.exists():
            raise ValueError("candidate already present")
        destination.parent.mkdir(exist_ok=True)
        destination.write_bytes(data)
        parent = git(canonical, "rev-parse", "HEAD")
        lint = subprocess.run(
            ["python3", "-I", "tools/lint.py", path, "data/catalog.json"],
            cwd=canonical, capture_output=True, text=True
        )
        (results / ("lint-" + destination.name + ".json")).write_text(lint.stdout)
        (results / ("lint-" + destination.name + ".stderr")).write_text(lint.stderr)
        if lint.returncode:
            raise RuntimeError("canonical lint failed\n" + lint.stdout + lint.stderr)
        git(canonical, "add", "--sparse", "--", path)
        git(canonical, "diff", "--cached", "--check")
        if git(canonical, "diff", "--cached", "--name-status") != "A\t" + path:
            raise ValueError("candidate must add exactly the requested file")
        git(canonical, "commit", "-qm", "Check W101 four350 " + destination.name)
        candidate = git(canonical, "rev-parse", "HEAD")
        (results / ("candidate-" + str(len(inventory) + 1) + ".commit")).write_text(
            git(canonical, "cat-file", "commit", candidate) + "\n"
        )
        inventory.append(dict(row, sourceCommit=os.environ["SOURCE_COMMIT"],
                              sourcePath=SOURCE_ROOT + "/" + path,
                              candidateParent=parent, candidateCommit=candidate))
        (results / destination.name).write_bytes(data)
    git(canonical, "checkout", "--quiet", "--detach", plan["canonicalBase"])
    if git(canonical, "status", "--porcelain"):
        raise ValueError("unexpected checkout changes")
    write_json(results / "prepared.json", inventory)


def check(workspace):
    canonical = workspace / "canonical"
    results = workspace / "results"
    batch = workspace / "batch"
    inventory = json.loads((results / "prepared.json").read_text())
    env = dict(os.environ, WS=str(canonical), BC=str(batch),
               OMA_FC=str(workspace / "formal"), CHECK_MEM="6G")
    outcomes = []
    for index, row in enumerate(inventory, 1):
        folder = results / ("file-" + str(index))
        folder.mkdir(exist_ok=True)
        work = batch / ("file-" + str(index))
        git(canonical, "checkout", "--quiet", "--detach", row["candidateParent"])
        if (canonical / row["path"]).exists():
            raise ValueError("candidate must be absent from its checked parent")
        if git(canonical, "status", "--porcelain"):
            raise ValueError("candidate parent is dirty")
        command = ["bash", "tools/batch_check.sh", "commit", str(work),
                   "w101-private-four350-" + str(index), row["candidateCommit"]]
        write_json(folder / "command.json", {
            "cwd": str(canonical), "argv": command,
            "environment": {key: env[key] for key in ("WS", "BC", "OMA_FC", "ELAN_HOME", "CHECK_MEM")},
            "source": row,
        })
        started = datetime.now(timezone.utc).isoformat()
        with (folder / "batch.stdout.txt").open("w") as output:
            process = subprocess.run(command, cwd=canonical, env=env, stdout=output, stderr=subprocess.STDOUT)
        for name in ("verdict.json", "sandbox.log", "lint.log", "lint.json", "diff.txt", "file", "times", "tail"):
            path = work / name
            if path.is_file():
                shutil.copyfile(path, folder / name)
        for name in ("cap.ok", "cap.no"):
            if (batch / name).is_file():
                shutil.copyfile(batch / name, folder / name)
        verdict_path = folder / "verdict.json"
        verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else {
            "verdict": "fault", "reason": "canonical batch returned without a verdict"
        }
        accepted = process.returncode == 0 and verdict.get("verdict") == "accepted"
        outcome = dict(row, processExit=process.returncode, started=started,
                       finished=datetime.now(timezone.utc).isoformat(), verdict=verdict,
                       accepted=accepted)
        outcomes.append(outcome)
        write_json(results / "outcomes.json", outcomes)
        print(json.dumps(outcome, ensure_ascii=False), flush=True)
        if not accepted:
            print((folder / "batch.stdout.txt").read_text()[-12000:], flush=True)
            raise SystemExit(1)
    if len(outcomes) != 2:
        raise ValueError("incomplete two-file check")
    (results / "all-accepted.txt").write_text("Both original canonical commit-mode checks accepted.\n")


if __name__ == "__main__":
    mode, root = sys.argv[1], Path(sys.argv[2]).resolve()
    if mode == "stage":
        stage(root)
    elif mode == "check":
        check(root)
    else:
        raise ValueError("unknown mode")
