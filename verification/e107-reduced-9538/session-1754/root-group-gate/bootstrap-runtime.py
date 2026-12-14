#!/usr/bin/env python3
"""Execute the pinned standard runtime recipe; report observed setup, not independent acceptance."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

RELATIVE_REPORT = "_run/runtime-setup/receipt.json"
BASE_MODULE = "FormalConjectures.ErdosProblems.«107»"
BASE_TARGET = "+" + BASE_MODULE
ARCHIVE_URL = "https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst"


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def require(value, message):
    if not value:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("request", "evidence", "formal", "runtime_home"):
        parser.add_argument("--" + name.replace("_", "-"), type=Path, required=True)
    args = parser.parse_args()
    request_bytes = args.request.read_bytes()
    request = json.loads(request_bytes)
    require(request.get("enabled") is True, "Reviewed request is disabled; no setup was executed")
    require(request["runtime_setup"]["mode"] == "same_run"
            and request["runtime_setup"]["report"] is None, "Expected an unresolved same-run receipt")
    recipe = identity(Path(__file__).read_bytes())
    require(recipe == {k: request["runtime_setup"]["recipe"][k] for k in recipe},
            "Bootstrap recipe differs from the reviewed immutable source")
    evidence, formal, runtime_home = (p.resolve() for p in (args.evidence, args.formal, args.runtime_home))
    report_path = evidence / RELATIVE_REPORT
    require(not report_path.parent.exists() and not runtime_home.exists(),
            "Runtime and setup output directories must be new")
    report_path.parent.mkdir(parents=True)
    runtime_home.mkdir(parents=True)
    runtime = request["runtime"]
    require(runtime["lean_release"] == "4.33.1", "This reviewed recipe is for Lean 4.33.1")
    own_run = {k: os.environ.get(k, "") for k in
               ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA")}
    require(all(own_run.values()), "Missing actual hosted run identity")
    receipt = {"schema": "e107-runtime-bootstrap-receipt-v1", "complete": False,
               "executed": False, "independently_authenticated": False,
               "github": own_run, "reviewed_request": identity(request_bytes),
               "recipe": recipe, "runtime": runtime, "commands": [],
               "lean_archive_sha256": None, "failure": None,
               "boundary": "TRUSTED_STANDARD_RUNTIME",
               "base_module": BASE_MODULE, "base_build_target": BASE_TARGET,
               "runtime_object_forest_independently_replayed": False}
    raw = report_path.parent / "raw"
    raw.mkdir()
    env = dict(os.environ, LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
    for setting in ("LEAN_PATH", "LEAN_SYSROOT", "OMA_FC_TEMPLATE",
                    "OMA_FC_SHARED_SOURCES", "OMA_CHECK_GIT_SOURCE"):
        require(not env.get(setting), "Unexpected inherited verification setting: " + setting)

    def run(label, argv, cwd, timeout=1800):
        stdout, stderr = raw / (label + ".stdout"), raw / (label + ".stderr")
        started = datetime.now(timezone.utc).isoformat()
        clock = time.monotonic()
        command = ["timeout", "--kill-after=30s", str(timeout) + "s"] + list(map(str, argv))
        with stdout.open("wb") as out, stderr.open("wb") as err:
            proc = subprocess.run(command, cwd=cwd, env=env, stdout=out, stderr=err)
        record = {"label": label, "argv": list(map(str, argv)), "executed_argv": command,
                  "cwd": str(cwd), "started_at_utc": started, "seconds": time.monotonic() - clock,
                  "completed": True, "exit_code": proc.returncode}
        for key, path in (("stdout", stdout), ("stderr", stderr)):
            record[key] = dict(path=path.relative_to(evidence).as_posix(), **identity(path.read_bytes()))
        receipt["commands"].append(record)
        receipt["executed"] = True
        require(proc.returncode == 0, "Runtime setup command failed: " + label)
        return stdout.read_bytes()

    try:
        require(run("formal-head", ["git", "rev-parse", "HEAD"], formal).decode().strip() == runtime["commit"],
                "Formal Conjectures revision differs")
        require((formal / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1",
                "Formal Conjectures toolchain differs")
        archive = runtime_home / "lean-4.33.1-linux.tar.zst"
        run("official-lean-download", ["curl", "--fail", "--silent", "--show-error",
            "--location", "--retry", "3", "--output", archive, ARCHIVE_URL], runtime_home, 1200)
        archive_digest = hashlib.sha256()
        with archive.open("rb") as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                archive_digest.update(block)
        observed_archive = {"bytes": archive.stat().st_size, "sha256": archive_digest.hexdigest()}
        receipt["archive"] = observed_archive
        receipt["lean_archive_sha256"] = observed_archive["sha256"]
        require(observed_archive["sha256"] == runtime["lean_archive_sha256"],
                "Official Lean archive digest differs")
        run("official-lean-extract", ["tar", "--zstd", "-xf", archive], runtime_home, 1200)
        lean_bin = runtime_home / "lean-4.33.1-linux/bin"
        env["PATH"] = str(lean_bin) + os.pathsep + env["PATH"]
        for name, key in (("lean", "compiler_sha256"), ("leanchecker", "leanchecker_sha256"),
                          ("lake", "lake_sha256")):
            require(hashlib.sha256((lean_bin / name).read_bytes()).hexdigest() == runtime[key],
                    "Installed runtime executable differs: " + name)
        run("lean-version", [lean_bin / "lean", "--version"], formal)
        run("pinned-mathlib-cache", [lean_bin / "lake", "exe", "cache", "get"], formal)
        manifest = (formal / "lake-manifest.json").read_bytes()
        require(hashlib.sha256(manifest).hexdigest() == runtime["lake_manifest_sha256"],
                "Dependency manifest changed")
        for package in json.loads(manifest)["packages"]:
            package_root = formal / ".lake/packages" / package["name"]
            rev = run("package-" + package["name"] + "-head", ["git", "rev-parse", "HEAD"],
                      package_root).decode().strip()
            require(rev == package["rev"], "Dependency revision differs: " + package["name"])
            require(run("package-" + package["name"] + "-clean",
                        ["git", "diff", "--name-only", "HEAD", "--"], package_root) == b"",
                    "Tracked dependency source changed: " + package["name"])
            if package["name"] == "mathlib":
                require(rev == runtime["mathlib_commit"], "Mathlib revision differs")
        # Bare .107 parses as a numeric Name component; the actual module uses the escaped string.
        # This exact spelling is source-confirmed in Lean 4.33.1, not claimed runtime-tested here.
        run("formal-erdos107-base", [lean_bin / "lake", "build", BASE_TARGET], formal)
        require(run("formal-clean", ["git", "diff", "--name-only", "HEAD", "--"], formal) == b"",
                "Tracked Formal Conjectures source changed")
        receipt.update(complete=True, lean_bin=str(lean_bin),
                       official_archive_digest_verified=True, original_formal_module_built=True)
        return 0
    except Exception as error:
        receipt["failure"] = str(error)
        return 1
    finally:
        report_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
        print(json.dumps({"complete": receipt["complete"], "failure": receipt["failure"],
                          "report": str(report_path)}, sort_keys=True))


if __name__ == "__main__":
    raise SystemExit(main())
