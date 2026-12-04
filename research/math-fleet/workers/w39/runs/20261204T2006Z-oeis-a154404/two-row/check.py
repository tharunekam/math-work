"""Run each Lean module independently in the pinned environment and audit its reported axioms."""

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import time
from pathlib import Path

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
COMPILER = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOCK = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
STATEMENT = "0272067ceb5dbe22f40398c65439db9d639994f3"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
PACKET = Path(__file__).resolve().parent


def require(condition, message):
    if not condition:
        raise ValueError(message)


def output(args, cwd):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked_environment(formal, results):
    require(output(["git", "rev-parse", "HEAD"], formal) == FORMAL, "formal repository pin")
    require(output(["git", "rev-parse", "HEAD"], formal / ".lake/packages/mathlib") == MATHLIB,
            "Mathlib pin")
    require(sha256(formal / "lake-manifest.json") == LOCK, "dependency lock")
    compiler = output(["elan", "which", "lean"], formal)
    version = output([compiler, "--version"], formal)
    require(COMPILER[:12] in version and "4.33.1" in version, "Lean compiler pin")
    paths = output(["lake", "env", "printenv", "LEAN_PATH"], formal).split(os.pathsep)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([str(results)] + [str((formal / p).resolve()) for p in paths if p])
    return compiler, version, env


def stage_modules(phase, manifest):
    if phase == "support":
        return ["OMAStatements/S_oeis_a154404", "ResidualCertificate", "BoundedCount",
                "WitnessLower", "FiniteRowCover", manifest["data"]]
    if phase == "assemble":
        return [manifest["final"], manifest["audit"]]
    index = int(phase[-1])
    return manifest["groups"][2 * index:2 * index + 2]


def prepare(results, side):
    subprocess.run(["node", str(PACKET / "build.mjs"), side, str(results)], check=True)
    source = PACKET.parent / "lean"
    statement = (source / "registered-statement.lean").read_bytes()
    blob = hashlib.sha1(f"blob {len(statement)}\0".encode() + statement).hexdigest()
    require(blob == STATEMENT, "registered source blob")
    destination = results / "OMAStatements/S_oeis_a154404.lean"
    destination.parent.mkdir(exist_ok=True)
    destination.write_bytes(statement)
    for name in ("ResidualCertificate", "BoundedCount", "WitnessLower"):
        shutil.copyfile(source / (name + ".lean"), results / (name + ".lean"))
    shutil.copyfile(PACKET / "FiniteRowCover.lean", results / "FiniteRowCover.lean")


def run_module(name, compiler, env, results, audit):
    source = name + ".lean"
    args = [compiler, source] if audit else [compiler, "-o", name + ".olean", source]
    label = Path(name).name
    log = results / (label + ".log")
    print(f"Starting {name}", flush=True)
    started = time.monotonic()
    with log.open("wb") as handle:
        try:
            proc = subprocess.run(args, cwd=results, env=env, stdout=handle,
                                  stderr=subprocess.STDOUT, timeout=360)
            status = proc.returncode
        except subprocess.TimeoutExpired:
            status = "timeout"
    record = {"module": name, "exit": status, "seconds": round(time.monotonic() - started, 3),
              "source_sha256": sha256(results / source), "log_sha256": sha256(log)}
    with (results / "commands.jsonl").open("a") as handle:
        handle.write(json.dumps(record) + "\n")
    print(json.dumps(record), flush=True)
    if status != 0:
        print(log.read_text(errors="replace"), flush=True)
        raise RuntimeError(f"Lean failed for {name}: {status}")


def audit_result(manifest, version, results):
    log = (results / (manifest["audit"] + ".log")).read_text()
    reports = {}
    for name in manifest["names"]:
        pattern = r"'" + re.escape(name) + r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = re.findall(pattern, log)
        require(len(matches) == 1, f"missing or duplicate axiom report for {name}")
        axioms = sorted(x.strip() for x in matches[0].split(",") if x.strip())
        require(set(axioms) <= ALLOWED, f"unexpected axioms for {name}: {axioms}")
        reports[name] = axioms
    commands = [json.loads(line) for line in (results / "commands.jsonl").read_text().splitlines()]
    phases = ["support", "batch0", "batch1", "batch2", "batch3", "assemble"]
    expected = [name for phase in phases for name in stage_modules(phase, manifest)]
    require([row["module"] for row in commands] == expected and all(row["exit"] == 0 for row in commands),
            "incomplete Lean compilation trace")
    result = {**manifest, "status": "kernel_checked", "conclusion": "first two Catalan rows excluded",
              "toolchain": version, "formal_commit": FORMAL, "mathlib_commit": MATHLIB,
              "statement_git_blob": STATEMENT, "root_established": False, "official_checked": False,
              "commands": commands, "axioms": reports}
    (results / "result.json").write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n")
    print(json.dumps(result, ensure_ascii=False), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--formal", type=Path, required=True)
    parser.add_argument("--side", choices=("odd", "even"), required=True)
    parser.add_argument("--phase", choices=("support", "batch0", "batch1", "batch2", "batch3", "assemble"),
                        required=True)
    args = parser.parse_args()
    results = args.results.resolve()
    results.mkdir(parents=True, exist_ok=True)
    if args.phase == "support":
        prepare(results, args.side)
    manifest = json.loads((results / "manifest.json").read_text())
    require(manifest["side"] == args.side, "parity mismatch")
    compiler, version, env = checked_environment(args.formal.resolve(), results)
    for name in stage_modules(args.phase, manifest):
        run_module(name, compiler, env, results, name == manifest["audit"])
    if args.phase == "assemble":
        audit_result(manifest, version, results)


if __name__ == "__main__":
    main()
