#!/usr/bin/env python3
"""Run development Lean checks in the pinned private FC environment.

This does not replace tools/check.sh for final submission verification.
All arguments are forwarded to the real Lean executable without a shell.
"""

import json
import os
from pathlib import Path
import subprocess
import sys


def main() -> int:
    config = json.loads(Path(__file__).with_name("environment.json").read_text())
    env = os.environ.copy()
    env["LEAN_PATH"] = config["direct_lean_path"]
    env.pop("LEAN_SRC_PATH", None)
    lean = str(Path(config["lean_bin"]) / "lean")
    return subprocess.run([lean, "-j1", *sys.argv[1:]], env=env).returncode


if __name__ == "__main__":
    sys.exit(main())
