#!/usr/bin/env python3
"""Stage immutable Savage Go modules and a frozen-target axiom audit."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

source, manifest_path, formal, results = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_text())
target = {
    'declaration': 'OMA.S_mo_455291.main',
    'proposition': 'OMA.S_mo_455291.SourceTarget',
    'statement_sha256': 'd4086427e8d4fa905072ff23cbaa82a23bb6d7d109af32dc1bb3bd7e4c1c8fab',
}
if manifest.get('target') != target or manifest.get('mode') not in {'development', 'complete'}:
    raise SystemExit('Invalid frozen target or verification mode')
if hashlib.sha256((source / 'SavageStatement.lean').read_bytes()).hexdigest() != target['statement_sha256']:
    raise SystemExit('Frozen source proposition changed')
if manifest['mode'] == 'complete' and target['declaration'] not in manifest['declarations']:
    raise SystemExit('Final theorem omitted from complete audit')
results.mkdir(parents=True, exist_ok=True)
certificate = source.parent / 'strict' / 'certificate.json'
expected_certificate = '35b9037de795a26074d65a422fd5c4dcd664e8876d484595ba7ec2182293a6a0'
if manifest.get('source_certificate_sha256') != expected_certificate or hashlib.sha256(certificate.read_bytes()).hexdigest() != expected_certificate:
    raise SystemExit('Source certificate binding mismatch')
(results / 'source-certificate.json').write_bytes(certificate.read_bytes())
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
if not declarations or len(declarations) != len(set(declarations)):
    raise SystemExit('Empty or repeated declaration list')
lines = ['import ' + name for name in names] + ['']
audit_lines = {}
for declaration in declarations:
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', declaration):
        raise SystemExit('Invalid declaration')
    lines += ['#check ' + declaration, '#print axioms ' + declaration]
    audit_lines[declaration] = len(lines)
if manifest['mode'] == 'complete':
    lines += ['', 'example : ' + target['proposition'] + ' := ' + target['declaration']]
data = ('\n'.join(lines) + '\n').encode()
(formal / 'SavageAudit.lean').write_bytes(data)
(results / 'SavageAudit.lean').write_bytes(data)
(results / 'audit-lines.json').write_text(json.dumps(audit_lines, indent=2) + '\n')
shutil.copyfile(manifest_path, results / 'manifest.json')
