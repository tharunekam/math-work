"""Check the two public Level18CrossSeed theorems using the pinned Lean and Mathlib.

For a fresh run, set --repository to a math-work checkout and pass a new --output
directory. The seven source files for the historical replay can be supplied with
--sources. Use --prepared-stage to resume the exact stage in the adjacent receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--repository', type=Path, required=True)
group = parser.add_mutually_exclusive_group(required=True)
group.add_argument('--output', type=Path)
group.add_argument('--prepared-stage', type=Path)
parser.add_argument('--sources', type=Path)
parser.add_argument('--profile', action='store_true', help='Use synchronous elaboration and print per-declaration times.')
args = parser.parse_args()
repository = args.repository.resolve()
receipt = json.loads((here / 'local-resource-receipt.json').read_text())
version = subprocess.check_output(['lean', '--version'], text=True)
if '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in version:
    parser.error(f'exact Lean 4.33.1 release required, found {version.strip()}')

def verify(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected['sha256']:
        raise ValueError(f'SHA-256 mismatch for {path}')

if args.prepared_stage:
    if args.sources:
        parser.error('--sources is for a fresh --output')
    stage = args.prepared_stage.resolve()
    for module, row in receipt['compiled_prerequisites'].items():
        verify(stage / (module + '.lean'), row['source'])
        verify(stage / (module + '.olean'), row['object'])
else:
    # This existing script also checks its historical twenty-class endpoint.
    stage = args.output.resolve()
    prior = repository / receipt['prerequisite_recipe']['path']
    raw = prior.read_bytes()
    if hashlib.sha1(f'blob {len(raw)}\0'.encode() + raw).hexdigest() != receipt['prerequisite_recipe']['git_blob']:
        parser.error('the historical prerequisite recipe differs from the pinned one')
    cmd = [sys.executable, str(prior), '--output', str(stage)]
    if args.sources:
        cmd.extend(['--sources', str(args.sources.resolve())])
    subprocess.run(cmd, check=True)

source = repository / receipt['target_source']['path']
verify(source, receipt['target_source'])
shutil.copyfile(source, stage / source.name)
env = dict(os.environ, LEAN_PATH=str(stage) + os.pathsep + os.environ['LEAN_PATH'], LEAN_NUM_THREADS='1')
lean = ['lean', '-j1', '-DwarningAsError=true']
flags = ['-DElab.async=false', '--profile'] if args.profile else []
subprocess.run([*lean, *flags, '-o', 'Level18CrossSeed.olean', source.name], cwd=stage, env=env, check=True)
names = ('Level18CrossSeed.meeting_paths', 'Level18CrossSeed.exclusions')
audit = 'import Level18CrossSeed\n\n' + ''.join(f'#print axioms {n}\n' for n in names)
(stage / 'CrossSeedAudit.lean').write_text(audit)
result = subprocess.check_output([*lean, 'CrossSeedAudit.lean'], cwd=stage, env=env, text=True)
print(result, end='', flush=True)
expected = {f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names}
if set(result.splitlines()) != expected or len(result.splitlines()) != len(names):
    raise ValueError('unexpected axiom audit')
subprocess.run(['leanchecker', '-v', 'Level18CrossSeed'], cwd=stage, env=env, check=True)
