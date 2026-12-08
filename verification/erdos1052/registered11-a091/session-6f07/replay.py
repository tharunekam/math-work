"""Reconstitute the proof-only submission tree and run the unmodified upstream checker."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


def git(repo, *args, data=None):
    return subprocess.check_output(["git", "-C", str(repo), *args], input=data).decode().strip()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("sources", type=Path)
    parser.add_argument("receipt_dir", type=Path)
    parser.add_argument("--case", choices=["prepare", "1", "2", "3"], required=True)
    args = parser.parse_args()
    canonical = args.canonical.resolve()
    receipts = args.receipt_dir.resolve()
    receipts.mkdir(parents=True, exist_ok=True)
    inputs = json.loads(Path(__file__).with_name("submission-tree.json").read_text())
    base = inputs["base"]
    paths = sorted(inputs["candidates"])
    if args.case == "prepare":
        assert git(canonical, "rev-parse", "HEAD") == base
        ancestors = inputs["canonical_ancestral_reductions"]
        git(canonical, "checkout", "--ignore-skip-worktree-bits", base, "--", *ancestors)
        for path, blob in ancestors.items():
            assert git(canonical, "hash-object", path) == blob
        for path in paths:
            blob = inputs["candidates"][path]
            source = (args.sources / Path(path).name).read_bytes()
            assert hashlib.sha256(source).hexdigest() == blob["source_sha256"]
            actual = git(canonical, "hash-object", "-w", "--stdin", data=source)
            assert actual == blob["git_blob"]
            target = canonical / path
            target.parent.mkdir(exist_ok=True)
            target.write_bytes(source)
            git(canonical, "update-index", "--add", "--cacheinfo", "100644", actual, path)
        assert git(canonical, "write-tree") == inputs["candidate_tree"]
        assert git(canonical, "diff", "--cached", "--name-only").splitlines() == paths
        git(canonical, "-c", "user.name=Proof verifier", "-c", "user.email=verification@users.noreply.github.com",
            "commit", "-qm", "Stock verification of three registered Erdős 1052 proofs")
        assert git(canonical, "rev-parse", "HEAD^") == base
        assert git(canonical, "rev-parse", "HEAD^{tree}") == inputs["candidate_tree"]
        write_json(receipts / "checkout.json", {"base": base, "tree": inputs["candidate_tree"],
                   "commit": git(canonical, "rev-parse", "HEAD"), "proofs": paths,
                   "checker_blob": git(canonical, "rev-parse", "HEAD:tools/check.sh")})
        return

    path = paths[int(args.case) - 1]
    assert git(canonical, "rev-parse", "HEAD^") == base
    assert git(canonical, "rev-parse", "HEAD^{tree}") == inputs["candidate_tree"]
    assert git(canonical, "hash-object", "tools/check.sh") == inputs["official_checker"]
    assert git(canonical, "hash-object", path) == inputs["candidates"][path]["git_blob"]
    case_dir = receipts / ("case-" + args.case)
    case_dir.mkdir(exist_ok=True)
    verdict_path = case_dir / "verdict.json"
    command = ["bash", "tools/check.sh", path, str(verdict_path)]
    started = time.monotonic()
    with (case_dir / "stdout.log").open("wb") as stdout, (case_dir / "stderr.log").open("wb") as stderr:
        result = subprocess.run(command, cwd=canonical, env={**os.environ, "OMA_CHECK_GIT_SOURCE": "1"},
                                stdout=stdout, stderr=stderr)
    verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else {}
    passed = result.returncode == 0 and verdict.get("verdict") == "accepted" and verdict.get("file") == path
    write_json(case_dir / "result.json", {"command": command, "exit_code": result.returncode, "accepted": passed,
               "source_sha256": inputs["candidates"][path]["source_sha256"], "elapsed_seconds": round(time.monotonic() - started, 2)})
    print(path, verdict.get("verdict"), result.returncode, flush=True)
    if not passed:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
