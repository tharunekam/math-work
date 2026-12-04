#!/usr/bin/env python3
"""Bind real compiler outcomes and transitive axiom reports to frozen sources."""
import hashlib
import json
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
manifest = json.loads((root / 'manifest.json').read_text())
lines = json.loads((root / 'audit-lines.json').read_text())
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
problems = []
results = {}
names = [entry['name'] for entry in manifest['modules']]
audit_source = ['import ' + name for name in names] + ['']
expected_lines = {}
for name in manifest['declarations']:
    audit_source += ['#check ' + name, '#print axioms ' + name]
    expected_lines[name] = len(audit_source)
expected_target = {'declaration': 'OeisA271648.main', 'proposition': 'OeisA271648.SourceConjecture', 'statement_sha256': 'a041d8df2a1c743f25b87183e55dc201aae2c5194a44835adcc1788046d26ae9'}
if manifest.get('mode') == 'complete':
    audit_source += ['', 'example : ' + expected_target['proposition'] + ' := ' + expected_target['declaration']]
if (manifest.get('target') != expected_target or
        manifest.get('mode') not in {'development', 'complete'} or
        hashlib.sha256((root/'Statement.lean').read_bytes()).hexdigest() != expected_target['statement_sha256']):
    problems.append('Frozen source target binding mismatch')
if manifest.get('scope') == 'standalone_complete_target':
    proof = (root / 'A271648Standalone.lean').read_bytes()
    if (names != ['A271648Standalone'] or manifest['mode'] != 'complete' or
            not proof.startswith((root / 'Statement.lean').read_bytes()) or
            len(proof) > 524288 or
            [s for s in proof.decode().splitlines() if s.startswith('import ')] != ['import Mathlib']):
        problems.append('Standalone frozen-statement or import binding mismatch')
if manifest.get('mode') == 'complete' and expected_target['declaration'] not in manifest['declarations']:
    problems.append('Full theorem omitted from complete audit')
if (root / 'A271648Audit.lean').read_bytes() != ('\n'.join(audit_source)+'\n').encode() or lines != expected_lines:
    problems.append('Audit source or location binding mismatch')

def diagnostics(name):
    messages = []
    try:
        rc = int((root / (name + '.exit')).read_text())
        if rc != 0:
            problems.append(name + ': compiler exit ' + str(rc))
        if (root / (name + '.stderr.log')).read_bytes():
            problems.append(name + ': nonempty stderr')
        for raw in (root / (name + '.messages.jsonl')).read_text().splitlines():
            if raw.strip():
                message = json.loads(raw)
                if not isinstance(message, dict) or message.get('severity') not in {'information','warning','error'}:
                    raise ValueError('invalid diagnostic')
                messages.append(message)
                if message['severity'] == 'error':
                    problems.append(name + ': Lean error')
                    print(json.dumps({'module':name,'diagnostic':message}))
        results[name] = {'compiler_rc': rc, 'errors': sum(x['severity']=='error' for x in messages), 'warnings': sum(x['severity']=='warning' for x in messages)}
    except (OSError, ValueError) as error:
        problems.append(name + ': ' + str(error))
    return messages

for entry in manifest['modules']:
    data = (root / (entry['name'] + '.lean')).read_bytes()
    if hashlib.sha256(data).hexdigest() != entry['sha256']:
        problems.append('Source digest mismatch: ' + entry['name'])
    diagnostics(entry['name'])
audit = diagnostics('audit')
axioms = {}
for declaration in manifest['declarations']:
    matches = [m for m in audit if Path(m.get('fileName','')).name == 'A271648Audit.lean' and m.get('pos',{}).get('line')==lines[declaration] and m.get('severity')=='information']
    if len(matches) != 1:
        problems.append('Missing or duplicate axiom report: ' + declaration)
        continue
    match = re.fullmatch(re.escape("'"+declaration+"' depends on axioms: [") + r'(.*)\]', matches[0].get('data','').strip(), flags=re.S)
    no_axioms = matches[0].get('data','').strip() == "'" + declaration + "' does not depend on any axioms"
    if not match and not no_axioms:
        problems.append('Malformed axiom report: ' + declaration)
        continue
    used = [] if no_axioms else [x.strip() for x in match.group(1).split(',')]
    if not no_axioms and (not all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', x) for x in used) or len(used) != len(set(used))):
        problems.append('Malformed axiom list: ' + declaration)
        continue
    used = sorted(used)
    axioms[declaration] = used
    if not set(used) <= allowed:
        problems.append('Disallowed transitive axiom: ' + declaration)
try:
    runner = int((root / 'runner.exit').read_text())
    if runner != 0: problems.append('Isolated runner failed')
except (OSError, ValueError):
    runner = None
    problems.append('Missing runner exit')
receipt = {'kind':'source_conjecture_kernel_check', 'full_target_proved':not problems and manifest['mode'] == 'complete', 'mode':manifest['mode'], 'official_checker_run':False, 'canonical_acceptance':False, 'statement_registered':False, 'target':expected_target,
    'evidence_commit':(root/'evidence-commit.txt').read_text().strip(),
    'modules':manifest['modules'], 'results':results, 'axioms':axioms, 'runner_rc':runner,
    'success':not problems, 'problems':problems}
receipt['scope'] = manifest.get('scope')
(root/'research-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps({'success':not problems,'problems':problems}))
sys.exit(0 if not problems else 1)
