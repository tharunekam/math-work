"""Check the pinned generic certificate semantics with the native Lean kernel."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path.cwd()
WORKER = ROOT / "worker"
FORMAL = ROOT / "formal"
RESULTS = ROOT / "results"
PACKAGE = WORKER / "research/math-fleet/workers/w9061635/verification/record-upper-bounds/level27-arithmetic/kernel-pilot/generic-native"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
COMPILER_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
BUDGET_SECONDS = 900
MODULE_TIMEOUT = 180

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()

def write_json(name, value):
    (RESULTS / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

def git_head(directory):
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=directory, text=True, encoding="utf-8").strip()

def audit(stdout, filename, expected, nonce, marker_line):
    messages, malformed = [], []
    for raw in stdout.decode("utf-8", errors="replace").splitlines():
        if not raw.strip():
            continue
        try:
            messages.append(json.loads(raw))
        except ValueError:
            malformed.append(raw)
    markers = [(index, message) for index, message in enumerate(messages)
               if message.get("data") == nonce and message.get("fileName") == filename
               and message.get("severity") == "information"
               and message.get("pos", {}).get("line") == marker_line
               and message.get("pos", {}).get("column") == 0]
    reports = []
    valid = not malformed and len(markers) == 1
    pattern = re.compile(r"^'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)\s*$")
    if len(markers) == 1:
        for message in messages[markers[0][0]+1:]:
            match = pattern.fullmatch(message.get("data", ""))
            if match is None:
                continue
            theorem = match.group(1)
            axioms = [word.strip() for word in (match.group(2) or "").split(",") if word.strip()]
            reports.append({"theorem": theorem, "axioms": axioms, "raw": message})
            valid = valid and theorem in expected and set(axioms) <= ALLOWED
            valid = valid and message.get("fileName") == filename and message.get("severity") == "information"
            valid = valid and not message.get("caption")
            valid = valid and message.get("pos", {}).get("line") == expected.get(theorem)
            valid = valid and message.get("pos", {}).get("column") == 0
    valid = valid and len(reports) == len(expected)
    valid = valid and {row["theorem"] for row in reports} == set(expected)
    valid = valid and not any(message.get("severity") == "error" for message in messages)
    return valid, {"reports": reports, "malformed_stdout": malformed, "markers": markers}

def main():
    RESULTS.mkdir(exist_ok=True)
    manifest = json.loads((PACKAGE / "manifest.json").read_text(encoding="utf-8"))
    if git_head(WORKER) != os.environ["HARNESS_PIN"]:
        raise ValueError("worker checkout differs from the immutable harness")
    if git_head(FORMAL) != "9097e2f90e66d2f6244209cb1c07f7120d17ec53":
        raise ValueError("formal-conjectures checkout differs from the stock pin")
    if git_head(FORMAL / ".lake/packages/mathlib") != "0df444a360eaa60ab8c11dca51a86af692955474":
        raise ValueError("Mathlib checkout differs from the stock pin")
    identities = json.loads((RESULTS / "native-identities.json").read_text(encoding="utf-8"))
    lean, lake = identities["lean"]["path"], identities["lake"]["path"]
    version = subprocess.check_output([lean, "--version"], text=True, encoding="utf-8").strip()
    if COMPILER_COMMIT not in version:
        raise ValueError("unexpected native compiler")
    sources = {}
    for module in manifest["modules"]:
        data = (WORKER / module["path"]).read_bytes()
        if len(data) != module["bytes"] or blob(data) != module["git_blob"]:
            raise ValueError("source identity mismatch for " + module["name"])
        text = data.decode("utf-8")
        if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b", text, re.M):
            raise ValueError("unapproved source declaration in " + module["name"])
        sources[module["name"]] = data
    rows = []
    passed = set()
    started = time.monotonic()
    for module in manifest["modules"]:
        name = module["name"]
        remaining = BUDGET_SECONDS - (time.monotonic() - started)
        if not set(module["dependencies"]) <= passed or remaining < 1:
            row = {"name": name, "native_exit": None, "accepted": False,
                   "status": "DEPENDENCY_FAILED" if not set(module["dependencies"]) <= passed else "BUDGET_EXHAUSTED"}
            rows.append(row)
            write_json("receipts.json", rows)
            print(json.dumps(row), flush=True)
            continue
        original = sources[name]
        filename = name + ".lean"
        guarded = original.decode("utf-8").rstrip("\n") + "\n"
        nonce = "W9061635_GENERIC_AUDIT_" + os.urandom(16).hex()
        marker_line = guarded.count("\n") + 1
        guarded += '#print "' + nonce + '"\n'
        expected = {}
        for theorem in module["audits"]:
            expected[theorem] = guarded.count("\n") + 1
            guarded += "#print axioms _root_." + theorem + "\n"
        (FORMAL / filename).write_text(guarded, encoding="utf-8", newline="\n")
        (RESULTS / (name + "-original.lean")).write_bytes(original)
        (RESULTS / (name + "-guarded.lean")).write_text(guarded, encoding="utf-8", newline="\n")
        object_relative = Path(".lake/build/lib/lean") / (name + ".olean")
        object_path = FORMAL / object_relative
        object_path.parent.mkdir(parents=True, exist_ok=True)
        object_path.unlink(missing_ok=True)
        command = [lake, "env", lean, "--json", "-j2", "-M6800", "-DwarningAsError=true",
                   "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-o", object_relative.as_posix(), filename]
        began = time.monotonic()
        utc = datetime.now(timezone.utc).isoformat()
        print(json.dumps({"starting": name, "command": command}), flush=True)
        process = subprocess.Popen(command, cwd=FORMAL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        timed_out = False
        termination = None
        try:
            stdout, stderr = process.communicate(timeout=min(MODULE_TIMEOUT, remaining))
            native_exit = process.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
            termination = subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                                         stdout=subprocess.PIPE, stderr=subprocess.PIPE)
            stdout, stderr = process.communicate()
            native_exit = None
            (RESULTS / (name + "-termination.stdout")).write_bytes(termination.stdout)
            (RESULTS / (name + "-termination.stderr")).write_bytes(termination.stderr)
        (RESULTS / (name + ".stdout")).write_bytes(stdout)
        (RESULTS / (name + ".stderr")).write_bytes(stderr)
        valid, reports = audit(stdout, filename, expected, nonce, marker_line)
        accepted = native_exit == 0 and not timed_out and object_path.is_file() and valid
        row = {
            "name": name, "accepted": accepted, "native_exit": native_exit,
            "harness_timeout": timed_out, "harness_exit": 124 if timed_out else native_exit,
            "terminated_process_exit": process.returncode if timed_out else None,
            "taskkill_exit": termination.returncode if termination is not None else None,
            "started_utc": utc, "seconds": round(time.monotonic()-began,3),
            "command": command, "working_directory": str(FORMAL), "source": module,
            "source_sha256": sha256(original), "guarded_sha256": sha256(guarded.encode("utf-8")),
            "stdout_sha256": sha256(stdout), "stderr_sha256": sha256(stderr),
            "axiom_audit": reports, "object_written": object_path.is_file(),
        }
        rows.append(row)
        if accepted:
            passed.add(name)
        write_json("receipts.json", rows)
        print(stdout.decode("utf-8", errors="replace"), end="", flush=True)
        print(stderr.decode("utf-8", errors="replace"), end="", file=sys.stderr, flush=True)
        print(json.dumps(row, ensure_ascii=False), flush=True)
    summary = {
        "source_commit": manifest["source_commit"], "harness_commit": os.environ["HARNESS_PIN"],
        "workflow_commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
        "lean_version": version, "compiler": identities,
        "scope": manifest["scope"], "modules": len(rows), "accepted_modules": len(passed),
        "expected_audits": sum(len(module["audits"]) for module in manifest["modules"]),
        "accepted": len(passed) == len(manifest["modules"]),
        "completed_utc": datetime.now(timezone.utc).isoformat(),
        "total_seconds": round(time.monotonic()-started,3),
        "stock_verdict": None, "finite_class_matrix_verdict": None,
    }
    write_json("summary.json", summary)
    print(json.dumps(summary, ensure_ascii=False), flush=True)
    if not summary["accepted"]:
        raise SystemExit(1)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        RESULTS.mkdir(exist_ok=True)
        write_json("harness-error.json", {"error": repr(error), "native_verdict": None})
        raise
