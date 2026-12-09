"""Replay the actual Mathlib QR theorem built in the current Lake project and audit its axioms."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

formal = Path.cwd().resolve()
output = formal.parent / 'results'
module = 'CofactorReciprocityQR'
theorem = 'Level18Uniform.reciprocity_seed'
env = {**os.environ, 'LEAN_PATH': os.pathsep.join([str(formal), os.environ['LEAN_PATH']])}
audit = formal / 'CofactorQRAudit.lean'
audit.write_text(f'import {module}\n#print axioms {theorem}\n', encoding='utf-8')
receipt = dict(source_commit=env['GITHUB_SHA'], source_sha256=hashlib.sha256((formal/(module+'.lean')).read_bytes()).hexdigest(), checks=[])
for label, cmd in [('kernel', ['leanchecker', '--verbose', module]), ('audit', ['lean', '-j1', '-DwarningAsError=true', audit.name])]:
    run = subprocess.run(cmd, env=env, capture_output=True, text=True)
    receipt['checks'].append(dict(label=label, command=cmd, exit=run.returncode, stdout=run.stdout, stderr=run.stderr))
    (output/'qr-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n', encoding='utf-8')
    print(run.stdout, run.stderr, flush=True)
    run.check_returncode()
    if label == 'audit':
        match = re.fullmatch(re.escape("'"+theorem+"' depends on axioms: [")+r'([^\]]*)\]',run.stdout.strip())
        assert match and set(match[1].split(', ')) <= {'propext','Classical.choice','Quot.sound'}
