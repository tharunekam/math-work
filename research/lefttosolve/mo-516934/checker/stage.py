#!/usr/bin/env python3
"""Stage hash-bound research sources and generate the complete declaration audit."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys

source, manifest_path, formal, results = map(Path, sys.argv[1:])
manifest = json.loads(manifest_path.read_text())
expected_target = {'declaration': 'MO516934.resolvedConclusions', 'proposition': 'MO516934Statement.FullSourceConclusions', 'statement_sha256': '818a0331639e7ec76911d9700c56b9c4224a66667ce17406828cb59144a57271', 'chain_statement_sha256': '870605f29a0ad2601725693619f7528171fa0e5ba68787bb2974f345445e5216'}
if manifest.get('full_target') != expected_target:
    raise SystemExit('Frozen full target binding mismatch')
if (hashlib.sha256((source/'MobiusStatement.lean').read_bytes()).hexdigest() != expected_target['statement_sha256'] or
        hashlib.sha256((source/'Statement.lean').read_bytes()).hexdigest() != expected_target['chain_statement_sha256']):
    raise SystemExit('Frozen statement changed')
if expected_target['declaration'] not in manifest['declarations']:
    raise SystemExit('Full theorem omitted from audit')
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
if not declarations or len(declarations) != len(set(declarations)):
    raise SystemExit('Empty or repeated declarations')
lines = ['import ' + name for name in names] + ['']
audit_lines = {}
for declaration in declarations:
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', declaration):
        raise SystemExit('Invalid declaration')
    lines += ['#check ' + declaration, '#print axioms ' + declaration]
    audit_lines[declaration] = len(lines)
lines += ['', 'example : MO516934.FullChainSufficiencyFalse := MO516934.fullCounterexample', 'example : MO516934Statement.FullSourceConclusions := MO516934.resolvedConclusions', 'example : MO516934Statement.FullSourceConclusions := main']
data = ('\n'.join(lines) + '\n').encode()
(formal / 'MO516934Audit.lean').write_bytes(data)
(results / 'MO516934Audit.lean').write_bytes(data)
(results / 'audit-lines.json').write_text(json.dumps(audit_lines, indent=2) + '\n')
shutil.copyfile(manifest_path, results / 'manifest.json')
