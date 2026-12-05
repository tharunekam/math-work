#!/usr/bin/env python3
"""Run one unchanged Lake command, recording its wall time, exit code and peak RSS."""

import json
import os
import resource
import subprocess
import sys
import time
from pathlib import Path

args = sys.argv[1:]
dest = Path(os.environ["W96_TIMING_DIR"])
stem = str(os.getpid())
(dest / (stem + ".command.json")).write_text(json.dumps(args) + "\n")
started = time.monotonic()
child = subprocess.run([os.environ["W96_REAL_LAKE"], *args])
elapsed = time.monotonic() - started
peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
code = child.returncode if child.returncode >= 0 else 128 - child.returncode
(dest / (stem + ".resource.txt")).write_text(
    f"elapsed_seconds={elapsed:.3f}\npeak_rss_kib={peak}\nexit={code}\n"
)
raise SystemExit(code)
