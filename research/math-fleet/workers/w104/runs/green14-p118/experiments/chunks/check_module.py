"""Run one independently importable Lean module using only the local build directory."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

parser = argparse.ArgumentParser()
parser.add_argument('--lean', type=Path, required=True)
parser.add_argument('--build', type=Path, required=True)
parser.add_argument('--memory-mb', type=int, default=850)
parser.add_argument('module')
args = parser.parse_args()
build = args.build.resolve()
name = args.module
lean = str(args.lean.resolve())
version = subprocess.check_output([lean, '--version'], text=True).strip()
if '4.33.1' not in version or '819816b2' not in version:
    raise ValueError('wrong Lean toolchain')
command = [lean, '-M', str(args.memory_mb), '-j1', '-o', name+'.olean', name+'.lean']
start = time.monotonic()
with (build/(name+'.log')).open('w') as log:
    result = subprocess.run(command, cwd=build, stdout=log, stderr=subprocess.STDOUT,
                            env={**os.environ, 'LEAN_PATH': str(build)})
usage = resource.getrusage(resource.RUSAGE_CHILDREN)
report = {'module': name, 'source_sha256': hashlib.sha256((build/(name+'.lean')).read_bytes()).hexdigest(),
          'version': version, 'command':command[1:], 'exit': result.returncode,
          'wall_seconds':round(time.monotonic()-start, 3),'cpu_seconds':round(usage.ru_utime+usage.ru_stime,3),
          'peak_kib':usage.ru_maxrss,'output':(build/(name+'.log')).read_text()}
(build/(name+'.json')).write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report), flush=True)
if result.returncode or 'sorryAx' in report['output']:
    raise SystemExit(1)
