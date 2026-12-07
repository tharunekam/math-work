"""Verify one local source with the original Lean 4.33.1 toolchain and retain its exact receipt."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path)
parser.add_argument("--seconds", type=int, default=180)
args = parser.parse_args()
source = args.source.resolve()
workspace = source.parents[3]
lean = workspace / "native-lean/toolchains/lean-4.33.1-linux/bin/lean"
command = [str(lean), "-j", "1", "-M", "1250", "-DwarningAsError=true", str(source)]
env = {**os.environ, "LEAN_PATH": (workspace / "native-lean/package-paths.txt").read_text().strip()}
start = time.monotonic()
timed_out = False
with source.with_suffix(".log").open("wb") as log:
    p = subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, env=env)
    try:
        status = p.wait(timeout=args.seconds)
    except subprocess.TimeoutExpired:
        timed_out = True
        p.kill()
        status = p.wait()
usage=resource.getrusage(resource.RUSAGE_CHILDREN)
data = {"source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(), "source_bytes": source.stat().st_size,
        "command": command, "wall_seconds": time.monotonic()-start, "user_seconds": usage.ru_utime,
        "max_rss_kib":usage.ru_maxrss,"exit":status,"timed_out":timed_out,
        "stdout": source.with_suffix(".log").read_text(errors="replace")}
source.with_suffix(".receipt.json").write_text(json.dumps(data,indent=2)+"\n")
print({**data,"stdout":data["stdout"][-1900:]})
raise SystemExit(status)
