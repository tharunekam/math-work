#!/usr/bin/env python3
"""Compile recovered modules against an already bootstrapped pinned OMA environment."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess

args = argparse.ArgumentParser()
args.add_argument("--lean", required=True)
args.add_argument("--packages", type=Path, required=True)
args.add_argument("modules", nargs="+")
flags = args.parse_args()
here = Path(__file__).resolve().parent
build = here / "build"
build.mkdir(exist_ok=True)
env = dict(os.environ)
paths = [build, *flags.packages.glob("*/.lake/build/lib/lean")]
env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
for name in flags.modules:
    source = here / (name + ".lean")
    if not source.exists():
        source = here / "upstream" / (name + ".lean")
    shutil.copyfile(source, build / source.name)
    print(f"Checking {name}", flush=True)
    with (build / (name + ".log")).open("w") as log:
        checked = subprocess.run(
            [flags.lean, "-j1", "-o", name + ".olean", source.name],
            cwd=build, env=env, stdout=log, stderr=subprocess.STDOUT,
        )
    print((build / (name + ".log")).read_text(), end="", flush=True)
    checked.check_returncode()
