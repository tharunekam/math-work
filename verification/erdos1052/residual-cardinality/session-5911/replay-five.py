"""Recompile the five-prime classification from this working branch and the pinned Mathlib."""

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(args, cwd, env, record):
    start = datetime.now(timezone.utc).isoformat()
    timer = time.monotonic()
    completed = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True)
    record.append({"command": args, "started_utc": start, "seconds": round(time.monotonic()-timer, 3),
                   "exit": completed.returncode, "stdout": completed.stdout, "stderr": completed.stderr})
    completed.check_returncode()
    return completed.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="checkout containing the lemmas directory")
    parser.add_argument("mathlib", type=Path, help="Mathlib checkout with its built project dependencies")
    parser.add_argument("work", type=Path, help="empty output directory")
    args = parser.parse_args()
    stage = args.work.resolve()
    stage.mkdir(parents=True, exist_ok=True)
    if any(stage.iterdir()):
        parser.error("the output directory already contains files")
    mathlib = args.mathlib.resolve()
    repo = args.repo.resolve()
    commands = []
    env = os.environ.copy()
    receipt = {"session": "sess-20261209-0345-5911", "modules": {}, "commands": commands}
    try:
        receipt["work_commit"] = run(["git", "rev-parse", "HEAD"], repo, env, commands).strip()
        revision = run(["git", "rev-parse", "HEAD"], mathlib, env, commands).strip()
        if revision != "0df444a360eaa60ab8c11dca51a86af692955474":
            raise ValueError("unexpected Mathlib revision " + revision)
        receipt["mathlib_commit"] = revision
        version = run(["lean", "--version"], stage, env, commands)
        if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
            raise ValueError("unexpected Lean version " + version)
        raw = run(["lake", "env", "printenv", "LEAN_PATH"], mathlib, env, commands).strip()
        env["LEAN_PATH"] = os.pathsep.join([str(stage), *(str((mathlib/p).resolve()) for p in raw.split(os.pathsep) if p)])
        def build(name):
            if name in receipt["modules"]:
                return
            src = repo / "lemmas" / (name + ".lean")
            for dep in re.findall(r"^import (Residual\w*)$", src.read_text(), re.M):
                build(dep)
            target = stage / src.name
            shutil.copyfile(src, target)
            run(["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", name+".olean", src.name],
                stage, env, commands)
            run(["leanchecker", name], stage, env, commands)
            receipt["modules"][name] = {"source_sha256": digest(src), "olean_sha256": digest(stage/(name+".olean"))}
        build("ResidualFiveClassification5911")
        names = ["no_five_prime_residual_41", "no_five_prime_residual_53", "no_five_prime_residual_31", "five_prime_residual_7_iff"]
        audit = stage / "Audit.lean"
        audit.write_text("import ResidualFiveClassification5911\n\n/-! Check all four final declarations. -/\n\n"
                         + "".join("#print axioms ResidualEffectiveBound."+n+"\n" for n in names))
        out = run(["lean", "-j1", "-DwarningAsError=true", audit.name], stage, env, commands)
        expected = {"ResidualEffectiveBound."+n for n in names}
        permitted = {"propext", "Classical.choice", "Quot.sound"}
        found = set()
        for line in out.splitlines():
            m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
            if not m or (set(m[2].split(", ")) if m[2] else set()) - permitted:
                raise ValueError(line)
            found.add(m[1])
        if found != expected:
            raise ValueError("incomplete axiom audit")
        receipt["verdict"] = "passed"
    finally:
        (stage/"receipt.json").write_text(json.dumps(receipt, indent=2)+"\n")


if __name__ == "__main__":
    main()
