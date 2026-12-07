#!/usr/bin/env python3
"""Bind real compiler outcomes and transitive axiom reports to frozen sources."""
import hashlib
import json
from pathlib import Path
import re
import runpy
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
expected_target = {'declaration': 'OMA.S_mo_455291.main', 'proposition': 'OMA.S_mo_455291.SourceTarget', 'statement_sha256': 'd4086427e8d4fa905072ff23cbaa82a23bb6d7d109af32dc1bb3bd7e4c1c8fab'}
if manifest.get('mode') == 'complete':
    audit_source += ['', 'example : ' + expected_target['proposition'] + ' := ' + expected_target['declaration']]
if (manifest.get('target') != expected_target or
        manifest.get('mode') not in {'development', 'complete'} or
        hashlib.sha256((root/'SavageStatement.lean').read_bytes()).hexdigest() != expected_target['statement_sha256']):
    problems.append('Frozen source target binding mismatch')
if manifest.get('mode') == 'complete' and expected_target['declaration'] not in manifest['declarations']:
    problems.append('Full theorem omitted from complete audit')
if (root / 'SavageAudit.lean').read_bytes() != ('\n'.join(audit_source)+'\n').encode() or lines != expected_lines:
    problems.append('Audit source or location binding mismatch')

expected_certificate = '35b9037de795a26074d65a422fd5c4dcd664e8876d484595ba7ec2182293a6a0'
if manifest.get('source_certificate_sha256') != expected_certificate or hashlib.sha256((root/'source-certificate.json').read_bytes()).hexdigest() != expected_certificate:
    problems.append('Source certificate binding mismatch')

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
    matches = [m for m in audit if Path(m.get('fileName','')).name == 'SavageAudit.lean' and m.get('pos',{}).get('line')==lines[declaration] and m.get('severity')=='information']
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
# Validate the separately imported, single-file submission and its own axiom reports.
standalone = manifest.get('standalone', {})
if standalone.get('name') != 'SavageStandalone' or standalone.get('declaration') != 'main':
    problems.append('Missing standalone submission binding')
builder = root / 'build_standalone.py'
if hashlib.sha256(builder.read_bytes()).hexdigest() != '7c03b23c4eb6cc9fd593817205923424d4fc08aaaaed91d7b54388c95d14bd20':
    raise SystemExit('Standalone builder digest mismatch')
build = runpy.run_path(str(builder))
submission = (root / 'SavageStandalone.lean').read_bytes()
if (names != build['NAMES'] or len(submission) >= 524288 or
        submission != build['assemble'](root) or
        hashlib.sha256(submission).hexdigest() != standalone.get('sha256')):
    problems.append('Standalone source binding mismatch')
diagnostics('SavageStandalone')
standalone_messages = diagnostics('standalone-audit')
standalone_declarations = ['main', 'OMA.S_mo_455291.Cert.seed_essential',
    'OMA.S_mo_455291.Cert.entry_essential', 'OMA.S_mo_455291.Cert.strict_cycle_essential']
standalone_lines = ['import SavageStandalone', '']
standalone_locations = {}
for declaration in standalone_declarations:
    standalone_lines += ['#check ' + declaration, '#print axioms ' + declaration]
    standalone_locations[declaration] = len(standalone_lines)
standalone_lines += ['', 'example : OMA.S_mo_455291.SourceTarget := main']
if ((root / 'SavageStandaloneAudit.lean').read_bytes() != ('\n'.join(standalone_lines)+'\n').encode() or
        json.loads((root/'standalone-audit-lines.json').read_text()) != standalone_locations):
    problems.append('Standalone audit source or locations mismatch')
for declaration in standalone_declarations:
    matches = [m for m in standalone_messages
        if Path(m.get('fileName','')).name == 'SavageStandaloneAudit.lean'
        and m.get('pos',{}).get('line') == standalone_locations[declaration]
        and m.get('severity') == 'information']
    if len(matches) != 1:
        problems.append('Missing or duplicate standalone axiom report: ' + declaration)
        continue
    value = matches[0].get('data','').strip()
    match = re.fullmatch(re.escape("'"+declaration+"' depends on axioms: [") + r'(.*)\]', value, flags=re.S)
    no_axioms = value == "'" + declaration + "' does not depend on any axioms"
    if not match and not no_axioms:
        problems.append('Malformed standalone axiom report: ' + declaration)
        continue
    used = [] if no_axioms else [x.strip() for x in match.group(1).split(',')]
    if (not all(re.fullmatch(r'[A-Za-z][A-Za-z0-9_.]*', x) for x in used) or
            len(used) != len(set(used)) or not set(used) <= allowed):
        problems.append('Disallowed standalone axiom report: ' + declaration)
    axioms['standalone:' + declaration] = sorted(used)
try:
    runner = int((root / 'runner.exit').read_text())
    if runner != 0: problems.append('Isolated runner failed')
except (OSError, ValueError):
    runner = None
    problems.append('Missing runner exit')
receipt = {'kind':'pending_statement_kernel_check', 'full_target_proved':not problems and manifest['mode'] == 'complete', 'mode':manifest['mode'], 'official_checker_run':False, 'canonical_acceptance':False, 'statement_registered':False, 'target':expected_target, 'source_certificate_sha256':expected_certificate,
    'evidence_commit':(root/'evidence-commit.txt').read_text().strip(),
    'modules':manifest['modules'], 'results':results, 'axioms':axioms, 'runner_rc':runner,
    'success':not problems, 'problems':problems}
receipt['standalone'] = standalone
(root/'research-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps({'success':not problems,'problems':problems}))
sys.exit(0 if not problems else 1)
