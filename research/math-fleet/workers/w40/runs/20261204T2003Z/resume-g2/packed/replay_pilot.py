"""Compile the packed propagation checker and its first concrete CNF refutation."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

HERE = Path(__file__).resolve().parent

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('lean', type=Path)
    p.add_argument('receipt', type=Path)
    args = p.parse_args()
    lean = str(args.lean.resolve())
    logs = []
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        for name in ('PBoard', 'PRows', 'PCheck', 'PCase39'):
            source = directory / (name + '.lean')
            shutil.copyfile(HERE / source.name, source)
            command = [lean, '-j1', '-DElab.async=false', '-s', '131072', '-o', name + '.olean', source.name]
            start = time.monotonic()
            r = subprocess.run(command, cwd=directory, env=dict(os.environ, LEAN_PATH=str(directory) + ':' + os.environ.get('LEAN_PATH', '')), capture_output=True, text=True)
            if r.returncode or r.stderr or 'warning:' in r.stdout or 'sorryAx' in r.stdout:
                raise RuntimeError((command,r.returncode,r.stdout,r.stderr))
            logs.append(dict(command=command, exit=r.returncode, seconds=round(time.monotonic()-start,3), stdout=r.stdout, stderr=r.stderr, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(), olean_sha256=hashlib.sha256((directory / (name + '.olean')).read_bytes()).hexdigest()))
    result = dict(lean=subprocess.check_output([lean,'--version'],text=True).strip(),modules=logs,
                  case='n00039',variables=1040,clauses=161,tree_leaves=9,rounds=17,
                  conclusion='The original 161-clause core has no satisfying Boolean valuation.')
    args.receipt.write_text(json.dumps(result,indent=2)+'\n')

if __name__ == '__main__':
    main()
