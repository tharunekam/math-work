"""Run the unmodified original checker on either exact Green reduction on macOS."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import resource
import shlex
import signal
import subprocess
import sys
import time


def git(directory, *arguments):
    return subprocess.check_output(
        ["git", "-C", str(directory), *arguments], text=True
    ).strip()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("canonical", type=Path)
    parser.add_argument("formal", type=Path)
    parser.add_argument("result", type=Path)
    arguments = parser.parse_args()
    canonical = arguments.canonical.resolve()
    formal = arguments.formal.resolve()
    result = arguments.result.resolve()
    result.mkdir(parents=True, exist_ok=True)

    assert platform.system() == "Darwin"
    assert platform.machine() == "x86_64"
    checker = canonical / "tools/check.sh"
    original_checker = "6098833f653126b3398d5827a352e3c171291b22"
    assert git(canonical, "hash-object", str(checker)) == original_checker
    assert git(formal, "rev-parse", "HEAD") == os.environ["FORMAL"]
    mathlib = formal / ".lake/packages/mathlib"
    assert git(mathlib, "rev-parse", "HEAD") == os.environ["MATHLIB"]
    source = canonical / os.environ["ITEM"]
    assert git(canonical, "hash-object", str(source)) == "f38f52e2d00fa28e8c22e147411c0f9253682de4"
    assert hashlib.sha256(source.read_bytes()).hexdigest() == (
        "30e73f503d747c696d60e013b7826cc84886ccba4b4a4b940f4d7fac66eabc9d"
    )

    environment = os.environ.copy()
    environment["OMA_FC"] = str(formal)
    environment.pop("OMA_FC_TEMPLATE", None)
    environment.pop("OMA_FC_SHARED_SOURCES", None)
    environment.pop("OMA_CHECK_GIT_SOURCE", None)
    elan = Path.home() / ".elan/bin/elan"
    assert elan.is_file(), f"Missing the installed pinned elan executable {elan}"
    lean = subprocess.check_output(
        [str(elan), "which", "lean"], cwd=formal, env=environment, text=True
    ).strip()
    environment["PATH"] = str(Path(lean).parent) + os.pathsep + environment["PATH"]
    version_hash = subprocess.check_output(
        [str(Path(lean).parent / "lake"), "env", lean, "--githash"], cwd=formal, env=environment, text=True
    ).strip()
    assert version_hash == os.environ["LEAN_COMMIT"]

    command = ["bash", str(checker), os.environ["ITEM"], str(result / "verdict.json")]
    write_json(result / "command.json", command)
    (result / "command.txt").write_text(shlex.join(command) + "\n", encoding="utf-8")
    inputs = json.loads((result / "input.json").read_bytes())
    inputs.update({
        "canonical_directory": str(canonical),
        "result_directory": str(result),
        "execution_platform": "macos-15-intel",
        "formal_commit": os.environ["FORMAL"],
        "mathlib_commit": os.environ["MATHLIB"],
        "lean_commit": version_hash,
    })
    write_json(result / "input.json", inputs)

    started = time.monotonic()
    timed_out = False
    with (result / "checker.stdout").open("wb") as stdout, (
        result / "checker.stderr"
    ).open("wb") as stderr:
        process = subprocess.Popen(
            command, cwd=canonical, env=environment,
            stdout=stdout, stderr=stderr, start_new_session=True,
        )
        try:
            returncode = process.wait(timeout=6800)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            returncode = 124

    (result / "checker.exit").write_text(str(returncode) + "\n", encoding="utf-8")
    execution = {
        "platform_system": platform.system(),
        "platform_release": platform.release(),
        "macos_version": platform.mac_ver()[0],
        "machine": platform.machine(),
        "command": command,
        "cwd": str(canonical),
        "wall_seconds": time.monotonic() - started,
        "exit_status": returncode,
        "outer_timeout_seconds": 6800,
        "outer_timeout_reached": timed_out,
        "original_build_timeout_seconds": 1200,
        "original_lean_timeout_seconds": 1800,
        "maxrss_units": "bytes on Darwin",
        "rusage_children_maxrss_raw": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
        "enforced_memory_limit_bytes": None,
        "checker_worktree_blob_after": git(canonical, "hash-object", str(checker)),
        "source_worktree_blob_after": git(canonical, "hash-object", str(source)),
        "formal_commit_after": git(formal, "rev-parse", "HEAD"),
        "mathlib_commit_after": git(mathlib, "rev-parse", "HEAD"),
    }
    write_json(result / "execution.json", execution)
    assert execution["checker_worktree_blob_after"] == original_checker
    assert execution["source_worktree_blob_after"] == "f38f52e2d00fa28e8c22e147411c0f9253682de4"
    assert execution["formal_commit_after"] == os.environ["FORMAL"]
    assert execution["mathlib_commit_after"] == os.environ["MATHLIB"]
    print(json.dumps(execution))
    return returncode


if __name__ == "__main__":
    sys.exit(main())
