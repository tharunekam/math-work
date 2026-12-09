"""Measure source-pinned pure Lean cases and retain original reduction diagnostics."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path.cwd()
DIRECTORY = Path("research/math-fleet/workers/w9061635/verification/record-upper-bounds/level27-arithmetic/kernel-pilot")
SOURCE_PIN = "18448e14454d6fed67ebd8815b4deb532066ffe4"
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BRANCH = "research/math-fleet/w9061635"
OUT = ROOT / "results" / "prefix-pilot"
OUT.mkdir(parents=True, exist_ok=True)
BUDGET_SECONDS = 600
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DEFINITION_CASES = {"OriginalPrefixPilotCore", "PrefixPilotOriginalDiagnostic", "PrefixPilotCore"}
CASES = [
    ("OriginalPrefixPilotCore", 0, 30),
    ("PrefixPilotOriginalDiagnostic", 0, 30),
    ("PrefixPilotCore", 0, 90),
    ("PrefixPilotSanity", 0, 30),
    ("PrefixPilot30000", 0, 90),
    ("PrefixPilot1000", 107, 120),
    ("PrefixPilot666", 478, 180),
    ("PrefixPilot0", 35979, 450),
]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def checkpoint(label):
    repository = ROOT / "evidence"
    relative = DIRECTORY / "native" / os.environ["GITHUB_RUN_ID"] / ("attempt-" + os.environ.get("GITHUB_RUN_ATTEMPT", "1"))
    destination = repository / relative
    destination.mkdir(parents=True, exist_ok=True)
    for path in OUT.iterdir():
        if path.is_file() and path.suffix not in {".olean", ".ilean"}:
            shutil.copyfile(path, destination / path.name)
    for name in ["bootstrap.json", "bootstrap.log", "queued-run-consolidation.json"]:
        path = ROOT / "results" / name
        if path.is_file():
            shutil.copyfile(path, destination / name)
    official = ROOT / "audit-results"
    if official.is_dir():
        shutil.copytree(official, destination / "official-priority", dirs_exist_ok=True)
    transcript = []
    def git(*arguments):
        try:
            completed = subprocess.run(["git", *arguments], cwd=repository, text=True,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=15)
            transcript.append({"arguments": arguments, "exit": completed.returncode, "stdout": completed.stdout})
            return completed.returncode
        except subprocess.TimeoutExpired as error:
            raw = error.stdout or b""
            transcript.append({"arguments": arguments, "exit": None, "timed_out": True,
                "stdout": raw.decode("utf-8", "replace") if isinstance(raw, bytes) else raw})
            return None
    git("add", "--", relative.as_posix())
    if git("diff", "--cached", "--quiet") == 0:
        return True
    if git("commit", "-m", "A059958(26) record " + label + " small-runner kernel receipt") != 0:
        print(json.dumps({"checkpoint": label, "published": False, "commands": transcript}), flush=True)
        return False
    for _ in range(2):
        if git("push", "origin", "HEAD:refs/heads/" + BRANCH) == 0:
            print(json.dumps({"checkpoint": label, "published": True}), flush=True)
            return True
        if git("pull", "--rebase", "--no-tags", "origin", BRANCH) != 0:
            break
    print(json.dumps({"checkpoint": label, "published": False, "commands": transcript}), flush=True)
    return False

def measure():
    source = ROOT / "worker" / DIRECTORY
    actual_pin = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT / "worker", text=True).strip()
    assert actual_pin == SOURCE_PIN
    identities = json.loads((ROOT / "results" / "native-identities.json").read_text(encoding="utf-8"))
    compiler = identities["lean"]["path"]
    version = subprocess.check_output([compiler, "--version"], text=True, encoding="utf-8").strip()
    assert COMPILER_COMMIT in version
    assert os.environ["MATH_SOURCE_PIN"] == SOURCE_PIN
    job_elapsed = time.time() - float(os.environ["PILOT_STARTED_EPOCH"])
    budget = min(BUDGET_SECONDS, max(0, 780 - job_elapsed))
    sources = {}
    for name, _, _ in CASES:
        original = source / (name + ".lean")
        code = original.read_text(encoding="utf-8")
        assert re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b|implemented_by", code) is None
        shutil.copyfile(original, OUT / original.name)
        sources[name] = digest(original)
    receipt = {
        "created_at": datetime.now(timezone.utc).isoformat(),
        "source": SOURCE_PIN,
        "harness_source": os.environ["HARNESS_SOURCE_PIN"],
        "compiler_version": version,
        "compiler_commit": COMPILER_COMMIT,
        "runner": "windows-latest",
        "memory_limit_mib": 3500,
        "harness_budget_seconds": round(budget, 3),
        "job_elapsed_at_start_seconds": round(job_elapsed, 3),
        "source_sha256": sources,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "cases": {},
        "full_pilot_passed": False,
    }
    started = time.monotonic()
    def save():
        receipt["elapsed_seconds"] = round(time.monotonic() - started, 3)
        (OUT / "receipts.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    for name, representatives, case_limit in CASES:
        remaining = budget - (time.monotonic() - started)
        timeout = min(case_limit, max(0, remaining - 30))
        if name == "PrefixPilot0":
            previous = receipt["cases"].get("PrefixPilot666", {})
            prediction = previous.get("seconds", float("inf")) * representatives / 478
            if previous.get("status") != "passed" or prediction > timeout:
                receipt["cases"][name] = {
                    "status": "deferred",
                    "reason": "The measured 478-root case does not establish completion within the available bounded budget.",
                    "predicted_seconds": prediction if prediction != float("inf") else None,
                    "available_seconds": round(timeout, 3),
                    "exit": None,
                    "timed_out": False,
                }
                save()
                checkpoint(name)
                return 1
        if timeout < 5:
            receipt["cases"][name] = {"status": "deferred", "reason": "Harness wall-time budget exhausted.",
                "exit": None, "timed_out": False, "available_seconds": round(timeout, 3)}
            save()
            checkpoint(name)
            return 1
        command = [compiler, "-j1", "-DElab.async=false", "-M3500", "-DwarningAsError=true",
            "-o", name + ".olean", name + ".lean"]
        receipt["cases"][name] = {"status": "running", "command": command,
            "timeout_seconds": round(timeout, 3), "representatives": representatives,
            "exit": None, "timed_out": False}
        save()
        case_started = time.monotonic()
        timed_out = False
        code = None
        terminated_returncode = None
        with (OUT / (name + ".log")).open("wb") as stream:
            process = subprocess.Popen(command, cwd=OUT,
                env=dict(os.environ, LEAN_PATH=str(OUT), LEAN_NUM_THREADS="1"),
                stdout=stream, stderr=subprocess.STDOUT)
            try:
                code = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                timed_out = True
                termination = subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE)
                (OUT / (name + ".termination.stdout")).write_bytes(termination.stdout)
                (OUT / (name + ".termination.stderr")).write_bytes(termination.stderr)
                terminated_returncode = process.wait(timeout=20)
        elapsed = time.monotonic() - case_started
        raw = (OUT / (name + ".log")).read_bytes()
        stdout = raw.decode("utf-8", "replace")
        reports = re.findall(r"depends on axioms: \[([^\]]*)\]|does not depend on any axioms", stdout)
        axioms = {value.strip() for group in reports for value in group.split(",") if value.strip()}
        obj = OUT / (name + ".olean")
        passed = code == 0 and obj.is_file() and not timed_out and (
            name in DEFINITION_CASES or len(reports) == 1 and axioms <= ALLOWED_AXIOMS)
        receipt["cases"][name] = {
            "command": command,
            "exit": code,
            "timed_out": timed_out,
            "termination_returncode": terminated_returncode,
            "status": "passed" if passed else "failed",
            "seconds": round(elapsed, 3),
            "timeout_seconds": round(timeout, 3),
            "user_seconds": None,
            "system_seconds": None,
            "child_maxrss_kib_cumulative": None,
            "resource_measurements_available": False,
            "representatives": representatives,
            "kind": "definition_diagnostic" if name in DEFINITION_CASES else "kernel_proof",
            "axiom_reports": len(reports),
            "axioms": sorted(axioms),
            "stdout": stdout,
            "stdout_sha256": hashlib.sha256(raw).hexdigest(),
            "source_sha256": sources[name],
            "object_sha256": digest(obj) if obj.is_file() else None,
        }
        save()
        checkpoint(name)
        print(json.dumps({"case": name, **receipt["cases"][name]}), flush=True)
        if not passed:
            return 1
    receipt["full_pilot_passed"] = True
    save()
    checkpoint("complete")
    return 0

if __name__ == "__main__":
    if sys.argv[1:] == ["--publish-only"]:
        raise SystemExit(0 if checkpoint("final") else 1)
    if sys.argv[1:]:
        raise SystemExit("Unexpected arguments")
    raise SystemExit(measure())
