"""Replay the coverage join and check every four-term witness using census chunks."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time

base = Path(__file__).resolve().parent
pop = Path(sys.argv[1]).resolve()
witness = Path(sys.argv[2]).resolve()
out = Path(sys.argv[3]).resolve()
manifest = json.loads((pop / 'manifest.json').read_bytes())
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
inputs = []
arguments = []
for chunk in manifest['chunks']:
    path = pop / chunk['name']
    if digest(path) != chunk['sha256']:
        raise ValueError(path)
    inputs.append([path.name, chunk['sha256'], chunk['prior']])
    arguments.extend([str(path), str(chunk['prior'])])
binary = out.with_suffix('.bin')
compile_cmd = ['c++', '-std=c++20', '-O3', '-Wall', '-Wextra', '-Werror', str(base / 'verify_crossings.cpp'), '-o', str(binary)]
run_cmd = [str(binary), *arguments, str(witness)]
start = time.monotonic()
subprocess.run(compile_cmd, check=True)
p = subprocess.run(run_cmd, capture_output=True, text=True)
receipt = dict(compile=compile_cmd, run=run_cmd, inputs=inputs, manifest_sha256=digest(pop/'manifest.json'), witness_sha256=digest(witness), sources={n:digest(base/n) for n in ['census.hpp','verify_crossings.cpp','replay.py']}, stdout=p.stdout, stderr=p.stderr, exit_status=p.returncode, seconds=round(time.monotonic()-start, 2))
out.write_text(json.dumps(receipt, indent=2)+'\n')
print(p.stdout, p.stderr, flush=True)
p.check_returncode()
