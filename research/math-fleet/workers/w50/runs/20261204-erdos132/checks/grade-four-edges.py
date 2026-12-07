from __future__ import annotations

import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(sys.argv[1]).resolve()
BUILD = Path(sys.argv[2]).resolve()
RUN = ROOT / 'research/math-fleet/workers/w50/runs/20261204-erdos132'
source_dir = RUN / 'certificates' / 'six-colour' / 'four-edges' / 'lean'
BUILD.mkdir(parents=True, exist_ok=True)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
env = dict(os.environ)
env['LEAN_PATH'] = str(BUILD) + os.pathsep + env.get('LEAN_PATH', '')
env['PYTHONIOENCODING'] = 'utf-8'

def cmd(args, cwd=BUILD):
    print('$', ' '.join(map(str, args)), flush=True)
    result = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True,
                            encoding='utf-8', errors='replace')
    print(result.stdout, end='', flush=True)
    print(result.stderr, end='', flush=True)
    print('exit', result.returncode, flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    return result.stdout + result.stderr

cmd(['git', 'rev-parse', 'HEAD'], ROOT)
cmd(['lean', '--version'])
sources = [source_dir / 'FourEdgeGeometry.lean', *sorted(source_dir.glob('FourEdgeCase*.lean')),
           *sorted(source_dir.glob('FourEdgeLabels*.lean')), RUN / 'geometry' / 'CircleOutlier.lean']
if len(sources) != 85:
    raise SystemExit(f'Expected 85 sources, saw {len(sources)}')
for path in sources:
    original = path.read_bytes()
    if re.search(rb'\b(sorry|admit|unsafe|native_decide)\b|^\s*axiom\s', original, re.M):
        raise SystemExit(f'Unexpected declaration or tactic in {path.name}')
    if path.stem == 'FourEdgeGeometry':
        audit = '#print axioms Erdos132.FourEdgeObstructions.necessary\n#print axioms Erdos132.FourEdgeObstructions.impossible_of_relabelling\n'
    elif path.stem.startswith('FourEdgeLabels'):
        names = re.findall(r'^theorem (noLabelled\d+)\b', original.decode('utf-8'), re.M)
        if not names:
            raise SystemExit('No labels found')
        audit = ''.join(f'#print axioms Erdos132.FourEdgeObstructions.{n}\n' for n in names)
    else:
        audit = ''
    print(f'{path.name} sha256={hashlib.sha256(original).hexdigest()}', flush=True)
    (BUILD / path.name).write_bytes(original)
    output = cmd(['lean', '-j1', '-s', '65536', '-o', path.stem + '.olean', path.name])
    if audit:
        (BUILD / 'Audit.lean').write_text(f'import {path.stem}\n' + audit, encoding='utf-8')
        output += cmd(['lean', '-j1', 'Audit.lean'])
    if re.search(r"declaration uses 'sorry'|sorryAx", output):
        raise SystemExit('Unsound declaration in output')
    if not ('depends on axioms' in output or 'does not depend on any axioms' in output):
        raise SystemExit(f'Missing axiom audit for {path.name}')
    for line in output.splitlines():
        if 'depends on axioms' in line:
            match = re.search(r'\[(.*?)\]', line)
            if not match or not set(x.strip() for x in match.group(1).split(',')) <= allowed:
                raise SystemExit(f'Unexpected axioms: {line}')
print('Checked the generic physical lemmas, 66 canonical obstructions, 168 relabelled obstructions and the circle algebra.', flush=True)
