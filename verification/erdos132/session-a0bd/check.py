#!/usr/bin/env python3
"""Replay only W50/w9061638 eight-site H1 after four token-separation spaces.

Session sess-20261211-2244-a0bd. Adapted from original driver blob
3d4b6d6dafa9db1156f4354bbb6ad54e2fe04aaf. All upstream checker bytes,
limits and warning behavior remain unchanged. A rejected verdict fails this job.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from datetime import datetime, timezone

CANONICAL = "aed6d05bc9a371117f7e354194ef9cb0a144dc64"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MANIFEST_SHA256 = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CANDIDATES = [
    {
        "name": "eight",
        "source_commit": os.environ["GITHUB_SHA"],
        "source_checkout": "evidence",
        "source_path": "lemmas/erdos132-session-a0bd/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean",
        "target_path": "proofs/erdos-132.R1.H1.R2.H3.R1.H2.R1.H1.lean",
        "sha256": "8d4d92f88e079783f410a3596f6d7ce478bb761349731e1d135fd685c26efbf4",
        "standalone": "OMAStandaloneEightA0bd.lean",
    },
]
EXPECTED_TOOLS_TREE = "0162c8146b04cd24bad4e8db44e56face36b9e58"
EXPECTED_CATALOG_BLOB = "9c9b1d20803851094031450fef9edfa7c1ff393a"
EXPECTED_PARENTS = {
    "statements/erdos-132.lean": "dbd51d6176978b2a6a89be618e5deb0843295f57",
    "reductions/erdos-132.R1.lean": "8251006dc208f183f4ee1af91a1d641a5fd0da69",
    "reductions/erdos-132.R1.H1.R2.lean": "bd8bbdf936d1e6819e773c36101c3e125abc8c51",
    "reductions/erdos-132.R1.H1.R2.H3.R1.lean": "dcb857e7d2bb042f3e41eaedafb8da229c365f13",
    "reductions/erdos-132.R1.H1.R2.H3.R1.H2.R1.lean": "3ff84e9a77879fa732bfddf3bf86957cd0c22929",
}

WORKSPACE = Path(os.environ["GITHUB_WORKSPACE"])
CHECKER = WORKSPACE / "checker"
PROJECT = WORKSPACE / "formal"
RESULTS = WORKSPACE / "results"


def timestamp():
    return datetime.now(timezone.utc).isoformat()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(checkout, *arguments):
    return subprocess.check_output(
        ["git", "-C", str(checkout), *arguments], text=True
    ).strip()


def write_json(path, record):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n")


def captured(command, directory, receipt, label, environment=None):
    receipt.mkdir(parents=True, exist_ok=True)
    started = timestamp()
    with (receipt / f"{label}.stdout").open("wb") as stdout:
        with (receipt / f"{label}.stderr").open("wb") as stderr:
            process = subprocess.run(
                command, cwd=directory, env=environment, stdout=stdout, stderr=stderr
            )
    record = {
        "command": command,
        "cwd": str(directory),
        "started_at": started,
        "finished_at": timestamp(),
        "exit_status": process.returncode,
        "stdout": f"{label}.stdout",
        "stderr": f"{label}.stderr",
        "stdout_sha256": sha256(receipt / f"{label}.stdout"),
        "stderr_sha256": sha256(receipt / f"{label}.stderr"),
    }
    write_json(receipt / f"{label}.command.json", record)
    print(json.dumps(record), flush=True)
    if process.returncode:
        print((receipt / f"{label}.stdout").read_text(errors="replace")[-12000:])
        print((receipt / f"{label}.stderr").read_text(errors="replace")[-12000:])
    return record


def prepare():
    RESULTS.mkdir(parents=True, exist_ok=True)
    assert git(CHECKER, "rev-parse", "HEAD") == CANONICAL
    assert git(CHECKER, "status", "--porcelain", "--untracked-files=all") == ""
    assert git(WORKSPACE / "evidence", "rev-parse", "HEAD") == os.environ["GITHUB_SHA"]
    assert git(CHECKER, "rev-parse", "HEAD:tools") == EXPECTED_TOOLS_TREE
    assert git(CHECKER, "rev-parse", "HEAD:data/catalog.json") == EXPECTED_CATALOG_BLOB
    for path, expected_blob in EXPECTED_PARENTS.items():
        assert git(CHECKER, "rev-parse", f"HEAD:{path}") == expected_blob, path
    original = WORKSPACE / "evidence/verification/erdos132/session-a0bd/original/source.lean"
    assert sha256(original) == "2aeaf8b3d707b37d3cd68b1b1c5ca243be96fb317eac007aed4caf021f041478"
    raw = original.read_bytes()
    assert raw.count("≤sqDist".encode()) == 4
    expected_repair = raw.replace("≤sqDist".encode(), "≤ sqDist".encode())
    assert expected_repair == (WORKSPACE / "evidence" / CANDIDATES[0]["source_path"]).read_bytes()
    assert subprocess.run(["git", "cat-file", "-e", f"HEAD:{CANDIDATES[0]['target_path']}"],
                          cwd=CHECKER, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0
    source_receipt = {
        "recorded_at": timestamp(),
        "workflow_commit": os.environ["GITHUB_SHA"],
        "canonical_commit": CANONICAL,
        "formal_commit": FORMAL,
        "candidates": [],
    }
    for candidate in CANDIDATES:
        source = WORKSPACE / candidate["source_checkout"] / candidate["source_path"]
        assert sha256(source) == candidate["sha256"], candidate["name"]
        destination = CHECKER / candidate["target_path"]
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, destination)
        assert sha256(destination) == candidate["sha256"]
        archived = RESULTS / candidate["name"] / candidate["target_path"]
        archived.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(destination, archived)
        prerequisites = subprocess.check_output(
            ["python3", "-I", "tools/proof_checkout.py", "--prerequisites", candidate["target_path"]],
            cwd=CHECKER, text=True
        ).splitlines()
        present = []
        for path in prerequisites:
            exists = subprocess.run(
                ["git", "cat-file", "-e", f"HEAD:{path}"],
                cwd=CHECKER, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
            )
            if exists.returncode == 0:
                subprocess.run(
                    ["git", "restore", "--source=HEAD", "--ignore-skip-worktree-bits", "--worktree", "--", path],
                    cwd=CHECKER, check=True
                )
                present.append({"path": path, "git_blob": git(CHECKER, "rev-parse", f"HEAD:{path}")})
        lint = captured(
            ["python3", "-I", "tools/lint.py", candidate["target_path"], "data/catalog.json"],
            CHECKER, RESULTS / candidate["name"], "lint"
        )
        assert lint["exit_status"] == 0, candidate["name"]
        lint_result = json.loads((RESULTS / candidate["name"] / "lint.stdout").read_text())
        assert not lint_result.get("errors"), lint_result
        source_receipt["candidates"].append({
            **candidate,
            "bytes": destination.stat().st_size,
            "git_blob": git(CHECKER, "hash-object", candidate["target_path"]),
            "prerequisites": present,
        })
    catalog = json.loads((CHECKER / "data/catalog.json").read_text())
    assert catalog["meta"]["upstreamCommit"] == FORMAL
    expected_status = {
        f"?? {candidate['target_path']}" for candidate in CANDIDATES
    }
    actual_status = set(git(CHECKER, "status", "--porcelain", "--untracked-files=all").splitlines())
    assert actual_status == expected_status, actual_status
    # Create a real, single-file local Git candidate directly on the canonical base.
    target = CANDIDATES[0]["target_path"]
    subprocess.run(["git", "add", "--sparse", "--", target], cwd=CHECKER, check=True)
    subprocess.run(["git", "-c", "user.name=tharunekam",
                    "-c", "user.email=87104995+tharunekam@users.noreply.github.com",
                    "commit", "--no-gpg-sign", "-m",
                    "[problem-erdos-132.R1.H1.R2.H3.R1.H2.R1.H1][sess-20261211-2244-a0bd] checkpoint: exact eight-site four-space candidate | remaining sorrys: 0"],
                   cwd=CHECKER, check=True)
    assert git(CHECKER, "rev-parse", "HEAD^") == CANONICAL
    assert git(CHECKER, "diff", "--name-status", CANONICAL, "HEAD") == "A\t" + target
    assert git(CHECKER, "status", "--porcelain", "--untracked-files=all") == ""
    source_receipt["clean_candidate_commit"] = git(CHECKER, "rev-parse", "HEAD")
    source_receipt["clean_candidate_parent"] = CANONICAL
    source_receipt["tools_tree"] = EXPECTED_TOOLS_TREE
    source_receipt["canonical_parent_blobs"] = EXPECTED_PARENTS
    source_receipt["checker_files"] = {
        path: {"sha256": sha256(CHECKER / path), "git_blob": git(CHECKER, "rev-parse", f"HEAD:{path}")}
        for path in ["tools/check.sh", "tools/lint.py", "tools/proof_checkout.py", "data/catalog.json"]
    }
    write_json(RESULTS / "sources.json", source_receipt)


def verify_environment():
    assert git(PROJECT, "rev-parse", "HEAD") == FORMAL
    assert (PROJECT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1"
    assert sha256(PROJECT / "lake-manifest.json") == MANIFEST_SHA256
    lean_version = subprocess.check_output(["lean", "--version"], cwd=PROJECT, text=True).strip()
    assert "4.33.1" in lean_version and LEAN_COMMIT in lean_version, lean_version
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    packages = []
    for package in manifest["packages"]:
        actual = git(PROJECT / manifest["packagesDir"] / package["name"], "rev-parse", "HEAD")
        assert actual == package["rev"], (package["name"], actual, package["rev"])
        packages.append({"name": package["name"], "commit": actual})
    record = {
        "recorded_at": timestamp(),
        "workflow_commit": os.environ["GITHUB_SHA"],
        "formal_commit": FORMAL,
        "manifest_sha256": MANIFEST_SHA256,
        "lean_version": lean_version,
        "packages": packages,
        "platform": subprocess.check_output(["uname", "-a"], text=True).strip(),
    }
    write_json(RESULTS / "environment.json", record)
    print(json.dumps(record), flush=True)
    return record



def import_build_timeout(official, verdict, receipt):
    if official["exit_status"] != 2 or verdict.get("verdict") != "fault":
        return False
    if not verdict.get("reason", "").startswith("could not build imported module "):
        return False
    if re.search(r"(?im)^\s*(?:error:|[^\n]*:\d+:\d+:\s*error:)", verdict.get("log", "")):
        return False
    stderr = (receipt / official["stderr"]).read_text(errors="replace")
    timing = re.search(r"(?:^|[ \t])build=([0-9]+(?:\.[0-9]+)?)", stderr)
    return timing is not None and float(timing.group(1)) >= 1190


def official_with_import_recovery(candidate, receipt, environment):
    attempts = []
    warmups = []
    for attempt in (1, 2):
        verdict_path = receipt / f"verdict-{attempt}.json"
        official = captured(
            ["bash", "tools/check.sh", candidate["target_path"], str(verdict_path)],
            CHECKER, receipt, f"official-{attempt}", environment
        )
        official["environment"] = {
            "OMA_FC": str(PROJECT), "OMA_CHECK_GIT_SOURCE": "1"
        }
        write_json(receipt / f"official-{attempt}.command.json", official)
        verdict = json.loads(verdict_path.read_text()) if verdict_path.exists() else {}
        attempts.append({"command": official, "verdict": verdict})
        if attempt == 2 or not import_build_timeout(official, verdict, receipt):
            break
        lint = json.loads((receipt / "preverify-lint.stdout").read_text())
        module = lint["imports"]
        assert verdict["reason"] == f"could not build imported module {module}"
        warmup = captured(
            ["timeout", "3600", "lake", "build", module],
            PROJECT, receipt, f"warm-imports-{attempt}", environment
        )
        warmups.append(warmup)
        write_json(receipt / "import-recovery.json", {
            "reason": "canonical imported-module build exceeded its 1200-second window",
            "module": module,
            "formal_commit": FORMAL,
            "attempts": attempts,
            "warmups": warmups,
        })
        if warmup["exit_status"] != 0:
            break
    write_json(receipt / "official.command.json", official)
    write_json(receipt / "verdict.json", verdict)
    write_json(receipt / "official-attempts.json", {
        "attempts": attempts, "warmups": warmups
    })
    return official, verdict, attempts, warmups


def verify(selected_name=None):
    environment_receipt = verify_environment()
    environment = dict(os.environ, OMA_FC=str(PROJECT), OMA_CHECK_GIT_SOURCE="1")
    summaries = []
    candidates = [item for item in CANDIDATES if selected_name is None or item["name"] == selected_name]
    for candidate in candidates:
        receipt = RESULTS / candidate["name"]
        target = CHECKER / candidate["target_path"]
        assert sha256(target) == candidate["sha256"]
        lint = captured(
            ["python3", "-I", "tools/lint.py", candidate["target_path"], "data/catalog.json"],
            CHECKER, receipt, "preverify-lint", environment
        )
        assert lint["exit_status"] == 0, candidate["name"]
        lint_result = json.loads((receipt / "preverify-lint.stdout").read_text())
        assert not lint_result.get("errors"), lint_result
        official, verdict, attempts, warmups = official_with_import_recovery(
            candidate, receipt, environment
        )
        accepted = official["exit_status"] == 0 and verdict.get("verdict") == "accepted"
        report = re.search(r"'OMA\.solution' depends on axioms:\s*\[([^\]]*)\]", verdict.get("log", ""))
        actual_axioms = {a.strip() for a in report.group(1).split(",") if a.strip()} if report else None
        accepted = accepted and actual_axioms is not None and actual_axioms <= STANDARD_AXIOMS
        accepted = accepted and "OMA guard: ok" in verdict.get("log", "")
        accepted = accepted and re.search(r"OMA_AUDIT_[0-9a-f]+", verdict.get("log", "")) is not None
        summary = {
            **candidate,
            "canonical_commit": CANONICAL,
            "workflow_commit": os.environ["GITHUB_SHA"],
            "lean_version": environment_receipt["lean_version"],
            "official": official,
            "official_attempts": attempts,
            "import_warmups": warmups,
            "verdict": verdict,
            "accepted": bool(accepted),
            "actual_axioms": sorted(actual_axioms) if actual_axioms is not None else None,
            "stock_checker_unchanged": git(CHECKER, "rev-parse", "HEAD:tools") == EXPECTED_TOOLS_TREE,
            "clean_diagnostics": False,
        }
        if accepted:
            standalone = PROJECT / candidate["standalone"]
            shutil.copyfile(target, standalone)
            assert sha256(standalone) == candidate["sha256"]
            diagnostic = captured(
                ["timeout", "1800", "lake", "env", "lean", "--json", candidate["standalone"]],
                PROJECT, receipt, "standalone", environment
            )
            messages = []
            invalid_json = []
            for line in (receipt / "standalone.stdout").read_text().splitlines():
                if not line.strip():
                    continue
                try:
                    message = json.loads(line)
                except json.JSONDecodeError:
                    invalid_json.append(line)
                    continue
                if message.get("severity") in {"warning", "error"}:
                    messages.append(message)
            stderr_bytes = (receipt / "standalone.stderr").stat().st_size
            clean = diagnostic["exit_status"] == 0 and not messages and not invalid_json and stderr_bytes == 0
            summary.update({
                "standalone": diagnostic,
                "diagnostics": messages,
                "non_json_output": invalid_json,
                "stderr_bytes": stderr_bytes,
                "clean_diagnostics": clean,
            })
        write_json(receipt / "summary.json", summary)
        summaries.append(summary)
        print(json.dumps({"candidate": candidate["name"], "accepted": summary["accepted"], "clean_diagnostics": summary["clean_diagnostics"]}), flush=True)
    write_json(RESULTS / "summary.json", {
        "finished_at": timestamp(),
        "canonical_commit": CANONICAL,
        "workflow_commit": os.environ["GITHUB_SHA"],
        "environment": environment_receipt,
        "candidates": summaries,
    })
    return all(item["accepted"] and item["clean_diagnostics"] for item in summaries)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("phase", choices=["prepare", "environment", "verify"])
    parser.add_argument("--candidate", choices=["eight"])
    args = parser.parse_args()
    if args.phase == "prepare":
        prepare()
    elif args.phase == "environment":
        verify_environment()
    elif not verify(args.candidate):
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

