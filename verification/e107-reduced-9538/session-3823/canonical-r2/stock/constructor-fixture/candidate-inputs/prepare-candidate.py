#!/usr/bin/env python3
"""Reconstruct the exact local candidate from canonical base, without remote writes."""
import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

SESSION = "sess-20261211-2010-3823"
TARGET = "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R2.lean"


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def object_id(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    checkout = args.checkout.resolve()
    output = args.output.resolve()
    packet = Path(__file__).resolve().parent
    record = {"session": SESSION, "started": now(), "status": "running", "commands": [],
              "remote_actions": [], "method": "canonical_base_plus_exact_git_commit_object"}

    def git(*arguments, stdin=None):
        command = ["git", "-C", str(checkout), *arguments]
        start = time.monotonic()
        completed = subprocess.run(command, input=stdin, capture_output=True)
        entry = {"command": command, "exit_code": completed.returncode,
                 "elapsed_seconds": time.monotonic() - start,
                 "stdout": completed.stdout.decode("utf-8", errors="replace"),
                 "stderr": completed.stderr.decode("utf-8", errors="replace"),
                 "stdout_sha256": sha256(completed.stdout), "stderr_sha256": sha256(completed.stderr)}
        if stdin is not None:
            entry["stdin_sha256"] = sha256(stdin)
        record["commands"].append(entry)
        require(completed.returncode == 0, "Git command failed: " + " ".join(arguments))
        return completed.stdout

    try:
        require(not output.is_relative_to(checkout), "receipt must be outside the candidate checkout")
        cfg = json.loads(args.config.read_bytes())
        require(cfg["session"] == SESSION, "unexpected session")
        manifest_bytes = (packet / "candidate/manifest.json").read_bytes()
        manifest = json.loads(manifest_bytes)
        raw = (packet / "candidate/commit.raw").read_bytes()
        source = (packet / "candidate/source.lean").read_bytes()
        construction = cfg["candidate_construction"]
        require(construction["method"] == record["method"], "unexpected construction method")
        require(sha256(manifest_bytes) == construction["manifest_sha256"], "manifest digest differs")
        require(sha256(raw) == construction["commit_raw_sha256"] == manifest["commit_raw_sha256"],
                "raw commit digest differs")
        require(manifest["head"] == cfg["candidate_commit"], "candidate head binding differs")
        require(manifest["canonical_base"] == cfg["upstream_base"], "canonical base binding differs")
        require(manifest["tree"] == cfg["candidate_tree"], "candidate tree binding differs")
        require(manifest["target"] == TARGET, "unexpected target")
        require(len(cfg["sources"]) == 1 and cfg["sources"][0]["path"] == TARGET,
                "exactly semantic R2 must be supplied")
        expected = cfg["sources"][0]
        require(len(source) == expected["bytes"] and sha256(source) == expected["sha256"]
                == manifest["source_sha256"], "candidate source length or SHA256 differs")
        require(object_id("blob", source) == expected["git_blob"] == manifest["source_blob"],
                "candidate source Git blob differs")
        require(object_id("commit", raw) == manifest["head"], "raw commit object identity differs")
        headers, message = raw.split(b"\n\n", 1)
        lines = headers.decode("utf-8").splitlines()
        require([line[5:] for line in lines if line.startswith("tree ")] == [manifest["tree"]],
                "raw commit must contain exactly the expected tree")
        require([line[7:] for line in lines if line.startswith("parent ")] == [manifest["canonical_base"]],
                "raw commit must have exactly the canonical base as parent")
        require(SESSION.encode() in message, "raw commit lacks the literal session identifier")
        require(git("rev-parse", "--show-object-format").decode().strip() == "sha1",
                "unexpected Git object format")
        require(git("rev-parse", "HEAD").decode().strip() == manifest["canonical_base"],
                "checkout is not the exact canonical base")
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(),
                "canonical base checkout is not clean")
        require(not git("ls-tree", "-z", "HEAD", "--", TARGET).strip(),
                "candidate target already exists at canonical base")
        destination = checkout / TARGET
        require(not destination.exists() and not destination.is_symlink(), "candidate target already exists")
        require(destination.parent.resolve().is_relative_to(checkout), "target parent leaves checkout")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(source)
        git("add", "--sparse", "--", TARGET)
        require(git("diff", "--cached", "--name-status", "HEAD").decode().splitlines()
                == ["A\t" + TARGET], "index must contain only semantic R2 addition")
        require(git("write-tree").decode().strip() == manifest["tree"], "constructed index tree differs")
        head = git("hash-object", "-t", "commit", "-w", "--stdin", stdin=raw).decode().strip()
        require(head == manifest["head"], "stored commit object differs")
        # The exact checked index and worktree already equal the recorded tree. Move only local HEAD.
        git("reset", "--soft", head)
        require(git("rev-parse", "HEAD").decode().strip() == head, "local HEAD differs")
        require(git("write-tree").decode().strip() == manifest["tree"], "index changed during soft reset")
        require(git("show", "-s", "--format=%P", "HEAD").decode().strip() == manifest["canonical_base"],
                "constructed HEAD does not have the sole canonical parent")
        require(git("cat-file", "commit", "HEAD") == raw, "stored raw commit bytes differ")
        require(git("diff", "--name-status", manifest["canonical_base"], "HEAD").decode().splitlines()
                == ["A\t" + TARGET], "constructed commit is not the sole A addition")
        require(not git("status", "--porcelain=v1", "--untracked-files=all").strip(),
                "constructed checkout is not clean")
        require(destination.read_bytes() == source, "candidate source changed during construction")
        record.update(status="candidate_constructed_clean", head=head, canonical_base=manifest["canonical_base"],
                      tree=manifest["tree"], source_blob=expected["git_blob"], source_sha256=expected["sha256"],
                      commit_raw_sha256=sha256(raw), manifest_sha256=sha256(manifest_bytes), clean=True)
        evidence = output.parent / "candidate-inputs"
        evidence.mkdir(parents=True, exist_ok=True)
        for name in ("source.lean", "commit.raw", "manifest.json"):
            shutil.copyfile(packet / "candidate" / name, evidence / name)
        shutil.copyfile(Path(__file__), evidence / "prepare-candidate.py")
        shutil.copyfile(args.config, evidence / "config.json")
        print(json.dumps({key:record[key] for key in ("status", "head", "canonical_base", "tree", "clean")}, indent=2))
        return 0
    except Exception as exc:
        record.update(status="failed", error=repr(exc))
        print(str(exc), file=sys.stderr)
        return 1
    finally:
        record["finished"] = now()
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_text(json.dumps(record, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    raise SystemExit(main())
