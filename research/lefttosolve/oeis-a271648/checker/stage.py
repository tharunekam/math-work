#!/usr/bin/env python3
"""Stage immutable A271648 modules and a frozen-target axiom audit."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

source, manifest_path, formal, results = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_text())
target = {
    'declaration': 'OeisA271648.main',
    'proposition': 'OeisA271648.SourceConjecture',
    'statement_sha256': 'a041d8df2a1c743f25b87183e55dc201aae2c5194a44835adcc1788046d26ae9',
}
if manifest.get('target') != target or manifest.get('mode') not in {'development', 'complete'}:
    raise SystemExit('Invalid frozen target or verification mode')
if hashlib.sha256((source / 'Statement.lean').read_bytes()).hexdigest() != target['statement_sha256']:
    raise SystemExit('Frozen source proposition changed')
if manifest['mode'] == 'complete' and target['declaration'] not in manifest['declarations']:
    raise SystemExit('Final theorem omitted from complete audit')
results.mkdir(parents=True, exist_ok=True)
(results / 'Statement.lean').write_bytes((source / 'Statement.lean').read_bytes())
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
if manifest.get('scope') == 'standalone_complete_target':
    proof = (source / 'A271648Standalone.lean').read_bytes()
    if names != ['A271648Standalone'] or manifest['mode'] != 'complete':
        raise SystemExit('Invalid standalone module graph')
    if not proof.startswith((source / 'Statement.lean').read_bytes()):
        raise SystemExit('Standalone no longer begins with the exact frozen statement')
    if [s for s in proof.decode().splitlines() if s.startswith('import ')] != ['import Mathlib']:
        raise SystemExit('Standalone requires exactly one Mathlib import')
    if len(proof) > 524288:
        raise SystemExit('Standalone exceeds source size limit')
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
(formal / 'A271648Audit.lean').write_bytes(data)
(results / 'A271648Audit.lean').write_bytes(data)
(results / 'audit-lines.json').write_text(json.dumps(audit_lines, indent=2) + '\n')
shutil.copyfile(manifest_path, results / 'manifest.json')
shutil.copyfile(manifest_path, formal / 'a271648-manifest.json')
