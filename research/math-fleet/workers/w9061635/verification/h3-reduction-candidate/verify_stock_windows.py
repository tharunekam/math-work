"""Run the unchanged stock checker through the native Windows Bash compatibility environment."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

ROOT = Path.cwd()
WORKER = ROOT / "worker"
CANONICAL = ROOT / "canonical"
FORMAL = ROOT / "formal"
RESULTS = ROOT / "stock-results"
SOURCE_RELATIVE = "research/math-fleet/workers/w9061635/verification/h3-reduction-candidate/reductions/oeis-a059958.R1.H2.R1.H3.R1.lean"
TARGET = "reductions/oeis-a059958.R1.H2.R1.H3.R1.lean"
SOURCE_COMMIT = "8bb2191d16fa2e5ee44132f02b7179978653bcf2"
SOURCE_BLOB = "97b9239fd68f3d906cf885513281c0fa4c6df356"
CANONICAL_COMMIT = "011441f1e7a48845896ec6527c08d583be64330e"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"

def output(command, directory):
    return subprocess.check_output(command, cwd=directory, text=True).strip()

def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    RESULTS.mkdir(exist_ok=True)
    for directory, expected in (
        (CANONICAL, CANONICAL_COMMIT),
        (FORMAL, FORMAL_COMMIT),
        (FORMAL / ".lake/packages/mathlib", MATHLIB_COMMIT),
    ):
        observed = output(["git", "rev-parse", "HEAD"], directory)
        if observed != expected:
            raise ValueError(f"source mismatch at {directory}: {observed}")
    if output(["git", "rev-parse", "HEAD"], WORKER) != os.environ["HARNESS_PIN"]:
        raise ValueError("worker checkout differs from the pinned harness")
    version = output(["lean", "--version"], FORMAL)
    if LEAN_COMMIT not in version:
        raise ValueError("unexpected Lean compiler")
    catalog = json.loads((CANONICAL / "data/catalog.json").read_text(encoding="utf-8"))
    if catalog["meta"]["upstreamCommit"] != FORMAL_COMMIT:
        raise ValueError("catalogue toolchain changed")
    source = WORKER / SOURCE_RELATIVE
    content = source.read_bytes()
    git_blob = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
    if git_blob != SOURCE_BLOB:
        raise ValueError("candidate source differs from its immutable blob")
    destination = CANONICAL / TARGET
    if destination.exists() and destination.read_bytes() != content:
        raise ValueError("prospective target differs from the authenticated candidate")
    destination.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, destination)
    shutil.copyfile(source, RESULTS / "candidate.lean")
    checker_files = {}
    for name in ("check.sh", "lint.py", "oma_stage.lean", "oma_audit.lean"):
        path = CANONICAL / "tools" / name
        checker_files[name] = sha256(path)
    command = [os.environ["OMA_WINDOWS_BASH"], "tools/check.sh", TARGET,
               (RESULTS / "stock-verdict.json").as_posix()]
    environment = dict(os.environ)
    environment["OMA_FC"] = FORMAL.as_posix()
    start = time.monotonic()
    timed_out = False
    native_exit = None
    try:
        process = subprocess.run(
            command, cwd=CANONICAL, env=environment,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=3600,
        )
        stdout, stderr = process.stdout, process.stderr
        native_exit = process.returncode
    except subprocess.TimeoutExpired as error:
        stdout, stderr = error.stdout or b"", error.stderr or b""
        timed_out = True
    (RESULTS / "stock-stdout.log").write_bytes(stdout)
    (RESULTS / "stock-stderr.log").write_bytes(stderr)
    verdict = None
    verdict_file = RESULTS / "stock-verdict.json"
    if verdict_file.is_file():
        verdict = json.loads(verdict_file.read_text(encoding="utf-8"))
    accepted = native_exit == 0 and verdict is not None and verdict.get("verdict") == "accepted"
    receipt = {
        "completed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source_commit": SOURCE_COMMIT,
        "source_blob": SOURCE_BLOB,
        "source_sha256": sha256(source),
        "source_path": SOURCE_RELATIVE,
        "upstream_target": TARGET,
        "canonical_commit": CANONICAL_COMMIT,
        "formal_commit": FORMAL_COMMIT,
        "mathlib_commit": MATHLIB_COMMIT,
        "harness_commit": os.environ["HARNESS_PIN"],
        "workflow_commit": os.environ["GITHUB_SHA"],
        "run_id": os.environ["GITHUB_RUN_ID"],
        "lean_version": version,
        "command": command,
        "working_directory": str(CANONICAL),
        "checker_files_sha256": checker_files,
        "bash_executable": os.environ["OMA_WINDOWS_BASH"],
        "bash_env_sha256": sha256(Path(os.environ["BASH_ENV"])),
        "checker_exit": native_exit,
        "harness_timeout": timed_out,
        "harness_exit": 124 if timed_out else native_exit,
        "seconds": round(time.monotonic() - start, 3),
        "stock_verdict": verdict,
        "accepted": accepted,
        "stdout_sha256": sha256(RESULTS / "stock-stdout.log"),
        "stderr_sha256": sha256(RESULTS / "stock-stderr.log"),
        "filing_status": "PROSPECTIVE_UNCLAIMED",
    }
    (RESULTS / "receipt.json").write_text(
        json.dumps(receipt, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(stdout.decode("utf-8", errors="replace"), end="", flush=True)
    print(stderr.decode("utf-8", errors="replace"), end="", file=sys.stderr, flush=True)
    print(json.dumps(receipt, ensure_ascii=False), flush=True)
    if timed_out:
        raise SystemExit(124)
    if not accepted:
        raise SystemExit(native_exit or 1)

if __name__ == "__main__":
    main()
