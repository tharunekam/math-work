"""Run the upstream checker against each isolated one-file change at one pinned base."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(os.environ["GITHUB_WORKSPACE"])
checker = root / "checker"
evidence = root / "evidence"
output = root / "results"
output.mkdir(exist_ok=True)
manifest = json.loads((evidence / "research/math-fleet/workers/w143/valuation-batch/manifest.json").read_text())
base = manifest["base"]


def git(directory, *args):
    return subprocess.check_output(["git", *args], cwd=directory)


def log_command(directory, args, dest):
    with dest.open("wb") as log:
        return subprocess.run(args, cwd=directory, stdout=log, stderr=subprocess.STDOUT).returncode


def verify(row):
    target, worker, revision = (row[key] for key in ("target", "worker", "revision"))
    assert re.fullmatch(r"Erdos1052\.erdos_1052(?:\.R[0-9]+\.H[1-4])+", target)
    assert re.fullmatch(r"w[0-9]+", worker) and re.fullmatch(r"[0-9a-f]{40}", revision)
    dest = output / worker
    dest.mkdir()
    path = "proofs/" + target + ".lean"
    git(evidence, "fetch", "--depth=1", "--filter=blob:none", "--no-tags", "origin", revision)
    source = git(evidence, "show", revision + ":research/math-fleet/workers/" + worker + "/" + path)
    assert hashlib.sha256(source).hexdigest() == row["sha256"]
    git(checker, "checkout", "--detach", "--quiet", base)
    assert not git(checker, "ls-tree", "HEAD", "--", path)
    (checker / "proofs").mkdir(exist_ok=True)
    (checker / path).write_bytes(source)
    git(checker, "add", "--sparse", "--", path)
    git(checker, "-c", "user.name=Math fleet verifier", "-c", "user.email=math-fleet@users.noreply.github.com", "commit", "--quiet", "-m", "Check " + target)
    tested = git(checker, "rev-parse", "HEAD").decode().strip()
    diff = git(checker, "diff", "--name-status", base, tested).decode().strip()
    assert diff == "A\t" + path
    subprocess.run([sys.executable, "-I", "tools/proof_checkout.py", path], cwd=checker, check=True)
    args = ["bash", "tools/check.sh", path, str(dest / "verdict.json")]
    (dest / "command.json").write_text(json.dumps(args) + "\n")
    status = log_command(checker, args, dest / "check.stdout")
    verdict_file = dest / "verdict.json"
    verdict = json.loads(verdict_file.read_text()) if verdict_file.exists() else {}
    if status == 2 and verdict.get("reason", "").startswith("could not build imported module "):
        module = verdict["imports"]
        (dest / "initial-verdict.json").write_bytes(verdict_file.read_bytes())
        (dest / "check.stdout").rename(dest / "initial-check.stdout")
        warm = log_command(root / "formal", ["timeout", "3600", "lake", "build", module], dest / "ancestor.stdout")
        if warm == 0:
            status = log_command(checker, args, dest / "check.stdout")
            verdict = json.loads(verdict_file.read_text())
    report = {**row, "command": args, "exit": status, "tested_commit": tested, "upstream_base": base,
              "diff": diff, "lean": subprocess.check_output(["lean", "--version"], text=True).strip(),
              "verdict": verdict}
    (dest / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    parent, step = target.rsplit(".", 1)
    expected = "OMA.R_" + parent.replace(".", "_") + "." + step
    result = status == 0 and verdict.get("ok") and verdict.get("verdict") == "accepted" and verdict.get("polarity") == "proof" and verdict.get("target") == expected and verdict.get("file") == path
    print(f"{worker} {target} exit={status} verdict={verdict.get('verdict')} reason={verdict.get('reason')}", flush=True)
    return bool(result)


assert re.fullmatch(r"[0-9a-f]{40}", base)
assert git(checker, "rev-parse", "HEAD").decode().strip() == base
assert len({row["target"] for row in manifest["proofs"]}) == len(manifest["proofs"])
assert len({row["worker"] for row in manifest["proofs"]}) == len(manifest["proofs"])
passed = []
for row in manifest["proofs"]:
    try:
        passed.append(verify(row))
    except (OSError, ValueError, subprocess.SubprocessError, AssertionError) as err:
        print(f"{row.get('worker')} verification error: {err!r}", flush=True)
        passed.append(False)
sys.exit(0 if passed and all(passed) else 1)
