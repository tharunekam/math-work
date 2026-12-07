import hashlib
import os
from pathlib import Path
import subprocess
import sys

env = os.environ.copy()
env["LEAN_PATH"] = str(Path.cwd()) + os.pathsep + env.get("LEAN_PATH", "")
for module in ("PlanarGram", "AntipodalUpperRanks", "AntipodalRankDirections"):
    source = Path(module + ".lean")
    print("SOURCE", source, hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
    command = ["lean.exe", "-j1", "-o", module + ".olean", str(source)]
    print("COMMAND", *command, flush=True)
    run = subprocess.run(command, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    sys.stdout.buffer.write(run.stdout)
    sys.stdout.flush()
    print("EXIT", module, run.returncode, flush=True)
    if run.returncode != 0 or b"sorryAx" in run.stdout:
        sys.exit(1)
