"""Recreate the 760695-site native certificate in a new temporary directory."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument('lean', type=Path, help='stock Lean 4.33.1 executable')
parser.add_argument('--keep', type=Path, help='empty output directory to retain')
args = parser.parse_args()
here = Path(__file__).resolve().parent
lean = str(args.lean.resolve())
version = subprocess.check_output([lean, '--version'], text=True).strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version
directory = args.keep or Path(tempfile.mkdtemp(prefix='w388-native-'))
directory = directory.resolve()
directory.mkdir(parents=True, exist_ok=True)
assert not list(directory.iterdir()), 'supply an empty directory'
print('Native output:', directory, flush=True)
reference = json.loads((here / 'full-native-audit.json').read_bytes())
checked = reference['compiler_and_sources']
for row in checked:
    name = row['module']
    path = here / (name + '.lean')
    if name == 'CoverBlock':
        path = here.parent.parent / 'CoverBlock.lean'
    elif name == 'BitCover':
        path = here.parent / 'BitCover.lean'
    assert hashlib.sha256(path.read_bytes()).hexdigest() == row['source_sha256']
    shutil.copyfile(path, directory / path.name)
shutil.copyfile(here / 'slices.json', directory / 'slices.json')
source = here.parent.parent.parent / 'protected-menu/gap-760696.json'
assert hashlib.sha256(source.read_bytes()).hexdigest() == reference['residue_assignment_sha256']
combined = directory / 'generated.lean'
subprocess.run(['node', str(here.parent / 'generate-bit.cjs'), str(source), str(combined), '4096', '10070'], check=True, cwd=directory)
assert hashlib.sha256(combined.read_bytes()).hexdigest() == reference['raw_mono_generator_output_sha256']
recreated = directory / 'regenerated'
subprocess.run(['python3', str(here / 'split-bitmap.py'), str(combined), str(recreated), '3'],
               check=True, stdout=(directory / 'generator.json').open('w'), cwd=directory)
for item in [*json.loads((here / 'slices.json').read_text())['sources'], 'slices.json']:
    assert (directory / item).read_bytes() == (recreated / item).read_bytes(), item
env = dict(os.environ, LEAN_PATH=str(directory), LEAN_NUM_THREADS='1')
for name in ['CoverBlock', 'BitCover']:
    command = [lean, '-j1', '-M1350', '-DElab.async=false', '-DwarningAsError=true', '--json',
               '--root=' + str(directory), '-o', name + '.olean', name + '.lean']
    with (directory / (name + '.stdout')).open('w') as output:
        subprocess.run(command, cwd=directory, env=env, stdout=output, stderr=subprocess.STDOUT, check=True)
    actual = [json.loads(line) for line in (directory / (name + '.stdout')).read_text().splitlines()]
    assert all(m['severity'] == 'information' for m in actual)
    assert [m['data'] for m in actual] == next(row['audits'] for row in checked if row['module'] == name)
subprocess.run(['python3', str(here / 'check-slices.py'), str(directory), lean, str(directory)],
               cwd=directory, env=env, check=True)
for row in checked[2:]:
    new = json.loads((directory / (row['module'] + '.receipt.json')).read_bytes())
    assert new['accepted'] and new['exit'] == 0 and new['audits'] == row['audits']
print('PASS: 66 compiled modules, 69 expected axiom audits, 760695 consecutive sites')
