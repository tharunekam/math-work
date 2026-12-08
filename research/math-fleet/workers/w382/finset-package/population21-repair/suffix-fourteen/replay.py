"""Replay the shared H1 foundations, each physical suffix, and their quantified conclusion."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

root = Path.cwd().resolve()
build = root / 'build'
evidence = root / 'receipt'
evidence.mkdir(exist_ok=True)
source = Path(sys.argv[1]).read_bytes()
original = source.decode()
stock = subprocess.check_output(['lean', '--version'], text=True).strip()
if '4.33.1' not in stock or '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' not in stock:
    raise RuntimeError(stock)
cases = [f'R14Case{i:02}' for i in range(12)]
imports = {'R14Basic': ['H1Masks'], 'R14Exhaust': ['R14Basic'], 'R14Transfer': ['H1Test']}
imports.update({case: ['H1Test'] for case in cases})
imports['R14Join'] = ['R14Exhaust', 'R14Transfer', *cases]
chunks = re.split(r'^-- (R14\w+)$', original, flags=re.M)
if list(imports) != chunks[1::2]:
    raise ValueError('Missing, duplicate or reordered module')
for name, body in zip(chunks[1::2], chunks[2::2]):
    text = ''.join('import '+dep+'\n' for dep in imports[name])+'\n'+body.lstrip()
    (build / (name+'.lean')).write_text(text, encoding='utf-8')
foundations = {'H1Physical': [], 'H1Masks': ['H1Physical'], 'H1Left': ['H1Masks'],
               'H1Right': ['H1Masks'], 'H1Test': ['H1Left','H1Right']}
dependencies = {**foundations, **imports}
audit = {}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name, deps in dependencies.items():
    if any(not audit[dep]['accepted'] for dep in deps):
        audit[name] = {'accepted': False, 'blocked_by': [dep for dep in deps if not audit[dep]['accepted']]}
        continue
    src = build / (name+'.lean')
    effect = os.environ.get('LEAN_MEMORY_MB','5500')
    cmd = ['lean', '-DwarningAsError=true', '-M'+effect, '-o', name+'.olean', name+'.lean']
    started = time.monotonic()
    path = evidence / (name+'.log')
    code = None
    with path.open('wb') as log:
        try:
            code = subprocess.run(cmd, cwd=build, env={**os.environ,'LEAN_PATH':str(build)},
                                  stdout=log, stderr=subprocess.STDOUT, timeout=900).returncode
        except subprocess.TimeoutExpired:
            pass
    stdout = path.read_text(encoding='utf-8', errors='replace')
    axiom_sets = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', stdout)
    axioms = sorted({x.strip() for group in axiom_sets for x in group.split(',') if x.strip()})
    accepted = code == 0 and 'sorryAx' not in stdout and set(axioms) <= allowed
    if '#print axioms' in src.read_text() and not axiom_sets and 'does not depend on any axioms' not in stdout:
        accepted = False
    audit[name] = {'accepted':accepted, 'command':cmd, 'exit':code, 'seconds':round(time.monotonic()-started,3),
                   'input_sha256':hashlib.sha256(src.read_bytes()).hexdigest(), 'axioms':axioms}
    summary = {'lean':stock, 'source_sha256':hashlib.sha256(source).hexdigest(), 'modules':audit}
    (evidence/'kernel.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(name, accepted, code, audit[name]['seconds'], axioms, flush=True)
    if not accepted:
        print(stdout[-3500:], flush=True)
(evidence/'kernel.json').write_text(json.dumps({'lean':stock,'source_sha256':hashlib.sha256(source).hexdigest(),'modules':audit}, indent=2)+'\n')
sys.exit(0 if audit['R14Join']['accepted'] else 1)
