#!/usr/bin/env python3
"""Stage exactly the manifest-bound Lean sources and an explicit axiom audit."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

source, manifest_path, formal, results = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_text())
expected_target = {'declaration':'A071324.median','proposition':'A071324.MedianConjecture','statement_sha256':'ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff'}
if manifest.get('full_target') != expected_target:
    raise SystemExit('Full target binding mismatch')
if hashlib.sha256((source/'A071324Statement.lean').read_bytes()).hexdigest() != expected_target['statement_sha256']:
    raise SystemExit('Original statement changed')
results.mkdir(parents=True, exist_ok=True)
names = []
for entry in manifest['modules']:
    name = entry['name']
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', name) or name in names:
        raise SystemExit('Invalid or repeated module')
    names.append(name)
    data = (source / (name + '.lean')).read_bytes()
    if hashlib.sha256(data).hexdigest() != entry['sha256']:
        raise SystemExit('Source digest mismatch: ' + name)
    (formal / (name + '.lean')).write_bytes(data)
    (results / (name + '.lean')).write_bytes(data)
declarations = manifest['declarations']
if len(declarations) != len(set(declarations)):
    raise SystemExit('Repeated declaration')
lines = ['import ' + name for name in names] + ['']
audit_lines = {}
for declaration in declarations:
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', declaration):
        raise SystemExit('Invalid declaration')
    lines.append('#check ' + declaration)
    lines.append('#print axioms ' + declaration)
    audit_lines[declaration] = len(lines)
lines += ['', 'example : A071324.MedianConjecture := A071324.median']
data = ('\n'.join(lines) + '\n').encode()
(formal / 'DivisorDensityAudit.lean').write_bytes(data)
(results / 'DivisorDensityAudit.lean').write_bytes(data)
(results / 'audit-lines.json').write_text(json.dumps(audit_lines, indent=2) + '\n')
shutil.copyfile(manifest_path, results / 'manifest.json')
