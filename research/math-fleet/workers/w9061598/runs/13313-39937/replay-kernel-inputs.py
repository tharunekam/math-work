"""Replay exact Lean source bytes in a numeric or Lucas certificate receipt."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('suite', choices=['floor-12582913', 'fixed-residual-floor', 'f8-certificate'])
parser.add_argument('--lean', default='lean', help='Lean 4.33.1 executable from the pinned project')
args = parser.parse_args()
root = Path(__file__).resolve().parent
sources = json.loads((root / f'{args.suite}-sources.json').read_text())
receipt = json.loads((root / f'{args.suite}-verification.json').read_text())
version = subprocess.check_output([args.lean, '--version'], text=True).strip()
if version != receipt['lean']:
    raise SystemExit(f'Kernel version mismatch: expected {receipt["lean"]}, observed {version}')
records = receipt.get('verifications', receipt.get('modules'))
with tempfile.TemporaryDirectory(prefix='erdos1052-kernel-') as folder:
    work = Path(folder)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(filter(None, [folder, os.getenv('LEAN_PATH')])))
    for item in records:
        stem = item['module']
        filename = stem + '.lean'
        source = sources[filename].encode()
        expected = item.get('source_sha256', item.get('sha256'))
        if hashlib.sha256(source).hexdigest() != expected:
            raise SystemExit(f'Source digest mismatch for {filename}')
        (work / filename).write_bytes(source)
        run = subprocess.run([args.lean, '-j1', '-o', stem + '.olean', filename],
                             cwd=work, env=env, capture_output=True, text=True)
        print(stem, run.returncode, run.stdout, run.stderr, flush=True)
        if run.returncode or run.stdout != item['stdout'] or run.stderr != item.get('stderr', ''):
            raise SystemExit(f'Kernel output differs from receipt for {filename}')
        if 'sorryAx' in run.stdout or 'warning:' in run.stdout:
            raise SystemExit(f'Unexpected axiom or warning for {filename}')
