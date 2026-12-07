from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

# Run inside the selected Lake environment, with three separate Git checkouts.
source, oma, evidence, build = (Path(z).resolve() for z in sys.argv[1:5])
mode = sys.argv[5]
author = source / 'part-2' / 'lean'
base = evidence / 'research/math-fleet/workers/w50/runs/20261204-erdos132/checks/mehta-part-two'
build.mkdir(parents=True, exist_ok=True)
env = dict(os.environ)
env['LEAN_PATH'] = str(build) + os.pathsep + os.pathsep.join(str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p)
env['PYTHONIOENCODING'] = 'utf-8'

def run(command, cwd=build):
    print('$', ' '.join(map(str, command)), flush=True)
    proc = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True,
                          encoding='utf-8', errors='replace')
    print(proc.stdout, end='', flush=True)
    print(proc.stderr, end='', flush=True)
    print('exit', proc.returncode, flush=True)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    return proc.stdout + proc.stderr

def head(path):
    return run(['git', 'rev-parse', 'HEAD'], path).strip()

def stage(name, path):
    dest = build / (name.replace('.', '/') + '.lean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    data = path.read_bytes()
    print(name, 'sha256', hashlib.sha256(data).hexdigest(), flush=True)
    dest.write_bytes(data)
    fn = dest.relative_to(build).as_posix()
    return run(['lean', '-j1', '-s', '65536', '-o', fn[:-5] + '.olean', fn])

assert head(source) == '83ad87b6d1ca47cb606b9518ca75f7042833d17f'
assert head(oma) == 'ee31f6fd336afcf8217adbcfca4810caa68abd72'
head(evidence)
run(['lean', '--version'])
permitted = {'propext', 'Classical.choice', 'Quot.sound'}
config = json.loads((author / 'comparator.json').read_text())
assert set(config['permitted_axioms']) == permitted
assert config['solution_module'] == 'Solution'
if mode == 'stock':
    # Compile the actual transitive closure in the older upstream toolchain.
    # Challenge.lean is the author's problem statement and is outside this closure.
    done = set()
    def visit(name):
        if name in done:
            return
        path = author / (name.replace('.', '/') + '.lean')
        if not path.exists():
            raise FileNotFoundError(path)
        lines = path.read_text(encoding='utf-8').splitlines()
        for line in lines:
            match = re.match(r'^\s*(?:public\s+|private\s+)?import\s+(.+)$', line)
            if match:
                for dep in match.group(1).split():
                    if dep == 'RareDistances' or dep.startswith('RareDistances.'):
                        visit(dep)
        stage(name, path)
        done.add(name)
    visit('Solution')
    print('Source modules compiled in stock Lean:', len(done), flush=True)
elif mode != 'author':
    raise SystemExit('Unknown toolchain mode')
stage('OMAStatements.S_erdos_132', oma / 'statements' / 'erdos-132.lean')
# The canonical statement itself contains a placeholder. The theorem proved here
# depends only on its definitions, as tested by the axiom report below.
output = stage('MehtaTransfer', base / 'MehtaTransfer.lean')
audit = build / 'VerifyEndpoints.lean'
names = [*config['theorem_names'],'Erdos132MehtaTransfer.counts_equal',
         'Erdos132MehtaTransfer.minima_equal','Erdos132MehtaTransfer.asymptotic']
audit.write_text('import MehtaTransfer\n' + '\n'.join('#print axioms '+n for n in names)+'\n',encoding='utf-8')
printed = run(['lean','-j1',audit.name])
for name in names:
    rows=[l for l in printed.splitlines() if "'"+name+"'" in l and 'axiom' in l]
    if len(rows) != 1:
        raise SystemExit('Missing exact axiom line for '+name)
    line=rows[0]
    if 'does not depend on any axioms' in line:
        continue
    match=re.search(r'\[(.*?)\]',line)
    if not match or not set(x.strip() for x in match.group(1).split(','))<=permitted:
        raise SystemExit('Unexpected axiom report: '+line)
print('RARE-DISTANCE ASYMPTOTIC HALF VERIFIED',mode,flush=True)
