"""Run the upstream lint and check.sh on a staged W104 A401119 root reduction."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

CHECKER = "79b77c7d2e9712f64412e890c98c5c47c0f29502"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
STATEMENT = "statements/oeis-a401119.lean"
STATEMENT_BLOB = "31bd532a378d07d1900cf213d0fac125832db78f"
TARGET = "type_of% @OMA.S_oeis_a401119.main"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def write_json(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--checker", type=Path, required=True)
    parser.add_argument("--formal", type=Path)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--lint-only", action="store_true")
    args = parser.parse_args()
    checker, source, results = (p.resolve() for p in (args.checker, args.candidate, args.results))
    results.mkdir(parents=True, exist_ok=True)
    if any(results.iterdir()):
        parser.error("use a new empty result folder to keep receipts from separate attempts distinct")
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("OMA_", "GH_", "GITHUB_", "ACTIONS_"))}
    record = {"mode": "lint_only" if args.lint_only else "official_checker_replay",
              "upstream_public_verdict": False, "accepted": False, "root_proved": False,
              "checker": CHECKER, "formal": FORMAL, "commands": []}

    def run(label, argv, cwd):
        with (results / (label + ".stdout")).open("wb") as output, (results / (label + ".stderr")).open("wb") as error:
            rc = subprocess.run(argv, env=env, cwd=cwd, stdout=output, stderr=error).returncode
        record["commands"].append({"step": label, "argv": argv, "cwd": str(cwd), "exit_code": rc})
        return rc

    try:
        require(git(checker, "rev-parse", "HEAD") == CHECKER, "wrong checker checkout")
        require(git(checker, "rev-parse", "HEAD:" + STATEMENT) == STATEMENT_BLOB, "wrong prerequisite blob")
        require(git(checker, "hash-object", STATEMENT) == STATEMENT_BLOB, "prerequisite source changed")
        require(not git(checker, "diff", "HEAD", "--name-only", "--", "tools", "data", "statements"), "modified canonical inputs")
        require(json.loads((checker / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"] == FORMAL,
                "catalog prerequisite pin changed")
        match = re.fullmatch(r"oeis-a401119\.R([123])\.lean", source.name)
        require(match and source.is_file() and not args.candidate.is_symlink(), "expected one ordinary root reduction file")
        relative = "reductions/" + source.name
        require(not git(checker, "ls-tree", "HEAD", "--", relative), "canonical reduction slot already occupied")
        dest = checker / relative
        dest.parent.mkdir(exist_ok=True)
        data = source.read_bytes()
        if dest.exists():
            require(not dest.is_symlink() and dest.read_bytes() == data, "checkout has different bytes at candidate path")
        else:
            shutil.copyfile(source, dest)
        record.update(file=relative, sha256=hashlib.sha256(data).hexdigest(), bytes=len(data),
                      git_blob=git(checker, "hash-object", relative), prerequisite=STATEMENT,
                      prerequisite_blob=STATEMENT_BLOB, evidence_commit=os.environ.get("GITHUB_SHA"))
        lint_rc = run("lint", [sys.executable, "-I", "tools/lint.py", relative, "data/catalog.json"], checker)
        lint = json.loads((results / "lint.stdout").read_text())
        require(lint_rc == 0 and lint["ok"], "upstream lint rejected the candidate")
        expected = {"file": relative, "type": "reduction", "target": TARGET,
                    "imports": "OMAStatements.S_oeis_a401119", "prerequisite": STATEMENT,
                    "theorem": "OMA.R_oeis_a401119_R" + match.group(1) + ".main"}
        require(all(lint.get(k) == v for k, v in expected.items()), "upstream lint target mismatch")
        require(2 <= len(lint["hypotheses"]) <= 4, "incorrect number of subproblems")
        record["lint_ok"] = True
        if not args.lint_only:
            require(args.formal is not None, "a pinned formal-conjectures checkout is required")
            formal = args.formal.resolve()
            require(git(formal, "rev-parse", "HEAD") == FORMAL, "wrong formal-conjectures checkout")
            require((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "wrong Lean version")
            env["OMA_FC"] = str(formal)
            rc = run("lean-version", ["lean", "--version"], formal)
            require(rc == 0, "Lean version probe failed")
            rc = run("official-check", ["bash", "tools/check.sh", relative, str(results / "verdict.json")], checker)
            verdict = json.loads((results / "verdict.json").read_text())
            record["official_checker_exit_code"] = rc
            record["official_verdict"] = verdict.get("verdict")
            require(rc == 0 and verdict.get("verdict") == "accepted" and verdict.get("ok") is True,
                    "official checker did not accept the reduction")
            require(all(verdict.get(k) == v for k, v in expected.items()), "official verdict target mismatch")
            require(dest.read_bytes() == data, "candidate bytes changed during the check")
            record["accepted"] = True
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as exc:
        record["error"] = str(exc)
        return 1
    finally:
        write_json(results / "result.json", record)
        print(json.dumps(record, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
