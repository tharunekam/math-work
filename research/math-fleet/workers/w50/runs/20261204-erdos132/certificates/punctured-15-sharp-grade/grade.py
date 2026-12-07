import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

base = Path.cwd()
packet = base / 'evidence' / os.environ['PKT']
out = base / 'punctured-fifteen-sharp-check'
out.mkdir()
rows = json.loads((packet / 'inputs.json').read_text())
(out / 'inputs.json').write_text(json.dumps(rows, indent=2) + '\n')
env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ['LEAN_PATH'])
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
passed = set()
receipts = []
version = subprocess.check_output(['lean', '--version'], text=True).strip()
if '4.33.1' not in version:
    raise RuntimeError(version)
previous = base / 'previous'
source_receipts = previous / 'receipts.json'
prior = {r['name']:r for r in json.loads(source_receipts.read_text())} if source_receipts.exists() else {}
for row in rows:
    name = row['name']
    source = base / row['checkout'] / row['path']
    target = out / (name + '.lean')
    data = source.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if digest != row['sha256']:
        raise ValueError((name, digest, row['sha256']))
    target.write_bytes(data)
    if re.search(rb'\b(?:sorry|admit|native_decide|leanTrustCompiler)\b|^\s*(?:axiom|unsafe)\s', data, re.M):
        raise ValueError(f'prohibited declaration {name}')
    missing = [s for s in row['imports'] if s.split('.')[0] not in {'Mathlib', 'Init', 'Std'} and s not in passed]
    result = {'name':name, 'commit':row['commit'], 'sha256':digest, 'lean_version':version}
    receipts.append(result)
    if missing:
        result['blocked_by'] = missing
        print(f'{name}: blocked by {missing}', flush=True)
        continue
    reuse = prior.get(name, {})
    if (reuse.get('sha256') == digest and reuse.get('lean_version') == version and
            reuse.get('exit_code') == 0 and all(set(xs) <= allowed for xs in reuse.get('axioms', {}).values())
            and all(any(k.rsplit('.', 1)[-1] == decl for k in reuse.get('axioms',{})) for decl in row['audit'])
            and (previous / (name + '.olean')).is_file()):
        shutil.copyfile(previous / (name + '.olean'), out / (name + '.olean'))
        shutil.copyfile(previous / (name + '.log'), out / (name + '.log'))
        result.update(exit_code=0, axioms=reuse['axioms'], origin_run=47856846615, command=reuse['command'])
        passed.add(name)
        continue
    cmd = ['lean', '-j1', '-o', name + '.olean', name + '.lean']
    proc = subprocess.run(cmd, cwd=out, env=env, capture_output=True, text=True)
    log = proc.stdout + proc.stderr
    print(log, flush=True)
    (out / (name + '.log')).write_text(log)
    result.update(command=cmd, exit_code=proc.returncode)
    matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    axioms = {k:sorted(x.strip() for x in v.split(',') if x.strip()) for k,v in matches}
    result['axioms'] = axioms
    met = all(any(k.rsplit('.', 1)[-1] == decl for k in axioms) for decl in row['audit'])
    if proc.returncode == 0 and met and all(set(v) <= allowed for v in axioms.values()):
        passed.add(name)
    (out / 'receipts.json').write_text(json.dumps(receipts, indent=2) + '\n')
(out / 'receipts.json').write_text(json.dumps(receipts, indent=2) + '\n')
sys.exit(len(passed) != len(rows))
