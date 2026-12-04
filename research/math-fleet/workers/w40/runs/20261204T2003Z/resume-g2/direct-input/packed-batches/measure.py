"""Compile one Lean module and retain its full output and resource receipt."""
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import sys
import time

source = Path(sys.argv[1])
compiler = os.environ.get("LEAN_BIN", "/tmp/fleet-toolchain-root/build/lean-4.33.1-linux/bin/lean")
search_path = os.environ.get("LEAN_PATH", "/tmp/w40data:/tmp/w40mask")
command = [compiler, "-j1", "-DElab.async=false", "--json", "-o", source.stem + ".olean", source.name]
start = time.monotonic()
result = subprocess.run(command, capture_output=True, env={**os.environ, "LEAN_PATH": ".:" + search_path})
elapsed = time.monotonic() - start
source.with_suffix(".log").write_bytes(result.stdout + result.stderr)
receipt = {
    "file": source.name,
    "command": command,
    "exit_code": result.returncode,
    "elapsed_sec": round(elapsed, 3),
    "peak_RSS_KiB": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
}
source.with_suffix(".json").write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
raise SystemExit(result.returncode)
