"""Record an actual pinned Lean-kernel run, without native_decide."""
import hashlib
import json
import pathlib
import resource
import subprocess
import time
from datetime import datetime, timezone

root = pathlib.Path(__file__).resolve().parent
lean = root.parents[1] / "checker_setup/runtime/bin/lean"
source = root / "Prefix258.lean"
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
before = digest(source)
started = datetime.now(timezone.utc).isoformat()
clock = time.monotonic()
command = [str(lean), "-j1", "-o", str(root / "Prefix258.olean"), str(source)]
try:
    p = subprocess.run(command, capture_output=True, text=True, timeout=600)
    code = p.returncode
    output = p.stdout + p.stderr
except subprocess.TimeoutExpired as e:
    code = 124
    output = (e.stdout or b"").decode() + (e.stderr or b"").decode()
log = root / "prefix258-kernel.log"
log.write_text(output)
receipt = {
    "scope": "finite n=8..257 only; not the all-n root",
    "official_root_checker": False,
    "command": command,
    "lean_version": subprocess.run([str(lean), "--version"], capture_output=True, text=True).stdout.strip(),
    "source_sha256_before": before,
    "source_sha256_after": digest(source),
    "log_sha256": digest(log),
    "started_utc": started,
    "finished_utc": datetime.now(timezone.utc).isoformat(),
    "elapsed_seconds": time.monotonic() - clock,
    "max_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    "exit_code": code,
    "accepted": code == 0 and before == digest(source),
    "all_n_proof": False,
}
(root / "prefix258-kernel-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt), flush=True)
raise SystemExit(code)
