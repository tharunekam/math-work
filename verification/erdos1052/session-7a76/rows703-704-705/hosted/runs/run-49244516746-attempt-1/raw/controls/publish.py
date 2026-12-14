#!/usr/bin/env python3
"""Publish immutable owned CI receipts with nonforced fetch/rebase/retry."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone

ROOT = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
WORK = ROOT / "ci-work"
PUBLICATION = WORK / "publication"
REPO = ROOT / "receipt-publisher"
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
REMOTE = "https://github.com/tharunekam/math-work.git"
PREFIX = "verification/erdos1052/session-7a76/rows703-704-705/hosted/runs"
SESSION = "sess-20261214-0603-7a76"
COMMANDS = []
ENV = {key: os.environ[key] for key in ("PATH", "LANG", "LC_ALL", "HOME", "TMPDIR") if key in os.environ}

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def utc():
    return datetime.now(timezone.utc).isoformat()

def sha(path):
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for data in iter(lambda: stream.read(1048576), b""):
            result.update(data)
    return result.hexdigest()

def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def command(argv, cwd=ROOT, required=True, timeout=180):
    start = time.monotonic()
    row = {"argv": argv, "cwd": str(cwd), "started_utc": utc(), "timeout_seconds": timeout}
    try:
        result = subprocess.run(argv, cwd=cwd, env=ENV, capture_output=True, timeout=timeout, check=False)
        row.update({"exit_code": result.returncode, "stdout": result.stdout.decode("utf-8", errors="replace"),
                    "stderr": result.stderr.decode("utf-8", errors="replace")})
        if required:
            require(result.returncode == 0, "Git publication command failed")
        return result
    except BaseException as exc:
        row["failure"] = type(exc).__name__ + ": " + str(exc)
        raise
    finally:
        row["elapsed_seconds"] = time.monotonic() - start
        row["finished_utc"] = utc()
        COMMANDS.append(row)
        write_json(WORK / "publish-commands.json", COMMANDS)

def git(*args, required=True):
    return command(["git", *args], cwd=REPO, required=required)

def main():
    result = {"status": "failed", "started_utc": utc(), "session_id": SESSION}
    try:
        require(os.environ.get("GITHUB_REPOSITORY") == "tharunekam/math-work", "Wrong repository")
        require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong branch")
        run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
        require(run_id.isdigit() and attempt.isdigit(), "Invalid run identifiers")
        owned = PREFIX + "/run-" + run_id + "-attempt-" + attempt
        result["owned_path"] = owned
        require(PUBLICATION.is_dir(), "No prepared publication; canonical bootstrap may have failed before producing receipts")
        index = {}
        for line in (PUBLICATION / "SHA256SUMS").read_text().splitlines():
            expected, relative = line.split("  ", 1)
            safe = PurePosixPath(relative)
            require(not safe.is_absolute() and ".." not in safe.parts and str(safe) == relative, "Unsafe evidence path")
            path = PUBLICATION / relative
            require(path.is_file() and not path.is_symlink() and sha(path) == expected, "Publication evidence hash differs")
            require(relative not in index, "Duplicate evidence path")
            index[relative] = expected
        files = {str(path.relative_to(PUBLICATION)) for path in PUBLICATION.rglob("*") if path.is_file()}
        require(set(index) | {"SHA256SUMS"} == files, "Publication index incomplete")
        require(not any(path.is_symlink() for path in PUBLICATION.rglob("*")), "Publication contains symlinks")
        token = os.environ.get("GITHUB_TOKEN")
        require(bool(token), "GitHub token unavailable for explicitly authorized receipt publication")
        # Credentials are confined to this exact GitHub host/remote and never logged.
        ENV.update({"GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_COUNT": "1",
                    "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                    "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + base64.b64encode(("x-access-token:" + token).encode()).decode()})
        command(["git", "clone", "--filter=blob:none", "--depth=1", "--single-branch", "--no-checkout",
                 "--branch", BRANCH, REMOTE, str(REPO)], timeout=300)
        git("sparse-checkout", "set", "--no-cone", "/" + PREFIX + "/")
        git("checkout", BRANCH)
        git("config", "user.name", "github-actions[bot]")
        git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
        destination = REPO / owned
        require(not destination.exists(), "Unique owned receipt path already exists; refusing overwrite")
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copytree(PUBLICATION, destination)
        git("add", "--", owned)
        staged = git("diff", "--cached", "--name-only", "-z").stdout.decode().split("\0")
        staged = [path for path in staged if path]
        require(staged and all(path.startswith(owned + "/") for path in staged), "Attempt to stage an unowned path")
        message = "[problem-Erdos1052.erdos_1052][" + SESSION + "] checkpoint: hosted rows703/704/705 generation and canonical receipts | remaining sorrys: unverified; receipt persistence only; broader H3 open"
        git("commit", "-m", message)
        for retry in range(8):
            # User-mandated cadence: every push is immediately preceded by pull --rebase.
            git("pull", "--rebase", "origin", BRANCH)
            pushed = git("push", "origin", "HEAD:refs/heads/" + BRANCH, required=False)
            if pushed.returncode == 0:
                published_commit = git("rev-parse", "HEAD").stdout.decode().strip()
                git("fetch", "--no-tags", "origin", BRANCH)
                git("merge-base", "--is-ancestor", published_commit, "FETCH_HEAD")
                local_tree = git("rev-parse", published_commit + ":" + owned).stdout.decode().strip()
                remote_tree = git("rev-parse", "FETCH_HEAD:" + owned).stdout.decode().strip()
                require(local_tree == remote_tree, "Published owned evidence tree failed readback")
                result.update({"status": "passed", "published_commit": published_commit,
                               "owned_tree": local_tree, "push_attempts": retry + 1,
                               "scope": "Receipt publication only; theorem verdicts are the recorded canonical row results."})
                break
            time.sleep(min(2 ** retry, 30))
        require(result["status"] == "passed", "Nonforced publication retries exhausted")
    except BaseException as exc:
        result["failure"] = type(exc).__name__ + ": " + str(exc)
    finally:
        result["finished_utc"] = utc()
        write_json(WORK / "publish-result.json", result)
        print(json.dumps(result, sort_keys=True), flush=True)
    return 0 if result["status"] == "passed" else 1

if __name__ == "__main__":
    sys.exit(main())
