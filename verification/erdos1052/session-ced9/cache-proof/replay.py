"""Strictly compile and independently kernel-check the exact finite-cache bridge."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import tempfile
import time

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('--input-dir', type=Path, required=True)
p.add_argument('--source', type=Path, required=True)
p.add_argument('--output-dir', type=Path, required=True)
a = p.parse_args()
a.input_dir = a.input_dir.resolve()
a.source = a.source.resolve()
a.output_dir = a.output_dir.resolve()
a.output_dir.mkdir(parents=True, exist_ok=True)
original = json.loads((a.input_dir / 'original-receipt.json').read_text())
for name in ('PureNumericDefault.lean', 'PureNumericDefault.olean'):
    group = 'sources' if name.endswith('.lean') else 'objects'
    assert sha(a.input_dir / name) == original[group][name]['sha256'], name
version = subprocess.run(['lean', '--version'], check=True, capture_output=True, text=True).stdout.strip()
assert '4.33.1' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version, version
commands = []
with tempfile.TemporaryDirectory(prefix='cache-bridge-', dir=a.output_dir) as tmp:
    work = Path(tmp)
    source = work / 'BaseThreeCache.lean'
    source.write_bytes(a.source.read_bytes())
    env = {**os.environ, 'LEAN_PATH': str(work) + os.pathsep + str(a.input_dir)}
    for label, argv in (
        ('compile', ['lean', '-j1', '-DElab.async=false', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false', '-DwarningAsError=true', '-M800', '-o', 'BaseThreeCache.olean', 'BaseThreeCache.lean']),
        ('kernel', ['leanchecker', '-v', 'BaseThreeCache']),
    ):
        start = time.monotonic()
        r = subprocess.run(argv, cwd=work, env=env, capture_output=True, timeout=120)
        stdout = a.output_dir / (label + '.stdout')
        stderr = a.output_dir / (label + '.stderr')
        stdout.write_bytes(r.stdout)
        stderr.write_bytes(r.stderr)
        commands.append({'label': label, 'argv': argv, 'exit_code': r.returncode,
                         'wall_seconds': time.monotonic() - start,
                         'stdout_sha256': sha(stdout), 'stderr_sha256': sha(stderr)})
        assert r.returncode == 0, (label, r.stdout.decode(), r.stderr.decode())
        assert not r.stderr, (label, r.stderr.decode())
    reports = (a.output_dir / 'compile.stdout').read_text().splitlines()
    expected = ['cachedPower_eq', 'filter_eq', 'test_eq']
    assert len(reports) == len(expected), reports
    for name, line in zip(expected, reports):
        assert 'E1052H3Ced9.Computation.' + name in line, line
        assert 'depends on axioms:' in line, line
        names = line.split('[', 1)[1].split(']', 1)[0].split(', ')
        assert set(names) <= {'propext', 'Classical.choice', 'Quot.sound'}, names
    receipt = {'session': 'sess-20261211-2240-ced9', 'lean_version': version,
               'source_sha256': sha(source), 'object_sha256': sha(work / 'BaseThreeCache.olean'),
               'source_git_blob': subprocess.run(['git', 'hash-object', str(source)], check=True, capture_output=True, text=True).stdout.strip(),
               'inherited_source_sha256': sha(a.input_dir / 'PureNumericDefault.lean'),
               'inherited_object_sha256': sha(a.input_dir / 'PureNumericDefault.olean'),
               'commands': commands, 'named_axiom_reports': reports,
               'result': 'strict compiler and independent kernel accepted',
               'scope': 'Generic exact cache correctness only. No new finite H3 row is discharged by this result.',
               'stock_verdict': None}
    (a.output_dir / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps({'result': receipt['result'], 'source_sha256': receipt['source_sha256']}))
