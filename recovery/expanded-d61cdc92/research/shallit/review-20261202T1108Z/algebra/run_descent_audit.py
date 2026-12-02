#!/usr/bin/env python3
"""Check only this audit file using pinned, read-only compiler/dependencies."""
import datetime
import hashlib
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / (sys.argv[1] if len(sys.argv) > 1 else "DescentAudit.lean")
RUNTIME = Path("/workspace/scratch/5785793eef56/lean-runtime")
LEAN = RUNTIME / "lean-4.33.1-linux/bin/lean"
FC = RUNTIME / "formal-conjectures"
PACKAGES = FC / ".lake/packages"


def git_head(path):
    return subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()


def main():
    pins = {"formal_conjectures": git_head(FC), "mathlib": git_head(PACKAGES / "mathlib")}
    assert pins == {
        "formal_conjectures": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    }, pins
    version = subprocess.check_output([str(LEAN), "--version"], text=True).strip()
    assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version
    lean_path = ":".join(str(x) for x in sorted(PACKAGES.glob("*/.lake/build/lib/lean")))
    command = [
        "flock", "--shared", "--timeout", "15", "--conflict-exit-code", "75",
        "/tmp/math-fresh-8d35-yhb1brft/verification.lock",
        "bwrap", "--ro-bind", "/", "/", "--bind", str(HERE), str(HERE),
        "--dev-bind", "/dev", "/dev", "--proc", "/proc", "--chdir", str(HERE),
        "--setenv", "LEAN_PATH", lean_path,
        "--setenv", "LEAN_NUM_THREADS", "2", str(LEAN), str(SOURCE),
    ]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    try:
        checked = subprocess.run(command, capture_output=True, text=True, timeout=90)
        output = checked.stdout + checked.stderr
        exit_code = checked.returncode
        timed_out = False
    except subprocess.TimeoutExpired as exc:
        output = (exc.stdout or b"") + (exc.stderr or b"")
        output = output.decode(errors="replace") if isinstance(output, bytes) else output
        exit_code = None
        timed_out = True
    log_name = SOURCE.stem + ".log"
    receipt_name = SOURCE.stem + "-receipt.json"
    (HERE / log_name).write_text(output)
    receipt = {
        "scope": (
            "Six quantified natural-number bounds for the conditional structured-filter argument"
            if SOURCE.name == "StructuredIndexAudit.lean" else
            "Four generic descent identities and local two-parent-row implication only"
        ),
        "source_file": SOURCE.name,
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "compiler_version": version,
        "pins": pins,
        "started_at_utc": started,
        "completed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "exit_code": exit_code,
        "timed_out": timed_out,
        "read_only_dependencies": True,
        "full_conjecture_proved": False,
        "official_checked": False,
        "log_sha256": hashlib.sha256(output.encode()).hexdigest(),
    }
    (HERE / receipt_name).write_text(json.dumps(receipt, indent=2) + "\n")
    print(output, end="")
    print(json.dumps(receipt, indent=2))
    raise SystemExit(exit_code if exit_code is not None else 124)


if __name__ == "__main__":
    main()
