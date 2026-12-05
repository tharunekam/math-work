"""Compile isolated proof modules in order and record their exact commands and output."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

args = argparse.ArgumentParser(description=__doc__)
args.add_argument("--lean", required=True)
args.add_argument("modules", nargs="+")
options = args.parse_args()
compiler = shutil.which(options.lean)
if compiler is None:
    raise SystemExit("Lean executable is unavailable")
version = subprocess.check_output([compiler, "--version"], text=True).strip()
if "819816b2" not in version:
    raise SystemExit("Unexpected Lean toolchain")
for name in options.modules:
    source = Path(name + ".lean")
    cmd = [compiler, "-j1", "-DautoImplicit=false", "-o", name + ".olean", str(source)]
    start = time.monotonic()
    print("checking", name, flush=True)
    with Path(name + ".log").open("w") as stream:
        with subprocess.Popen(cmd, stdout=stream, stderr=subprocess.STDOUT) as process:
            _, status, usage = os.wait4(process.pid, 0)
            process.returncode = os.waitstatus_to_exitcode(status)
            code = process.returncode
    output = Path(name + ".log").read_text()
    verified = (code == 0 and Path(name+".olean").is_file()
                and all(w not in output for w in ["sorryAx", "warning:", "error:"]))
    row = dict(module=name, lean=version, command=cmd,
               source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
               exit=code, output=output, verified=verified,
               elapsed_seconds=round(time.monotonic()-start, 3),
               peak_kib=usage.ru_maxrss,
               lean_path=os.environ.get("LEAN_PATH"))
    if verified:
        row["olean_sha256"] = hashlib.sha256(Path(name+".olean").read_bytes()).hexdigest()
    Path(name+".json").write_text(json.dumps(row, indent=2)+"\n")
    print(name, row["exit"], row["elapsed_seconds"], row["peak_kib"], flush=True)
    if not verified:
        raise SystemExit(1)
