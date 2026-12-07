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
audit_source += ['', 'example : A071324.MedianConjecture := A071324.median', 'example : A382837Density.DensityExists := A382837Density.density_exists', 'example : ∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d) := A382837Density.positive_density_exists']
density_target = {'proposition':'A382837Density.DensityExists','statement_module':'TotientDensityTarget','statement_sha256':'a8739abe3cd3dcec94717733a9cbbf1b16dd4275e01fc3ec4b62b6aeb51d2adf','full_theorem':'A382837Density.density_exists'}
median_guard = {'declaration':'A071324.median','proposition':'A071324.MedianConjecture','statement_sha256':'ff3bd03c574cdebd29d672194cf938ddbfe02a645af61c44eb1f7aa4eb69b0ff'}
positive_target = {'declaration': 'A382837Density.positive_density_exists', 'proposition_lean': '∃ d : ℝ, 0 < d ∧ Filter.Tendsto A382837Density.frequency Filter.atTop (nhds d)'}
if manifest.get('source_faithful_positive_target') != positive_target:
    problems.append('Unconditional positive-density target binding mismatch')
if manifest.get('kind') != 'complete_density_target_development' or manifest.get('density_target') != density_target:
    problems.append('Complete density target mismatch')
if hashlib.sha256((root/'TotientDensityTarget.lean').read_bytes()).hexdigest() != density_target['statement_sha256']:
    problems.append('Density target source changed')
if manifest.get('dependency_type_guard') != median_guard or hashlib.sha256((root/'A071324Statement.lean').read_bytes()).hexdigest() != median_guard['statement_sha256']:
    problems.append('Median dependency binding mismatch')
if not {'A071324.median','A382837Density.DensityExists','A382837Density.density_exists','A382837Density.positive_density_exists'} <= set(manifest['declarations']):
    problems.append('Dependency theorem or target proposition missing from audit')
if (root / 'DivisorDensityAudit.lean').read_bytes() != ('\n'.join(audit_source)+'\n').encode() or lines != expected_lines:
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
    matches = [m for m in audit if Path(m.get('fileName','')).name == 'DivisorDensityAudit.lean' and m.get('pos',{}).get('line')==lines[declaration] and m.get('severity')=='information']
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
receipt = {'kind':'unregistered_complete_density_kernel_check', 'full_target_proved':not problems, 'official_checker_run':False, 'canonical_acceptance':False, 'statement_registered':False, 'density_target':density_target, 'source_faithful_positive_target':positive_target, 'positive_density_proved':not problems,
    'separate_median_dependency_guard':median_guard, 'separate_median_dependency_checked':not problems,
    'evidence_commit':(root/'evidence-commit.txt').read_text().strip(),
    'modules':manifest['modules'], 'results':results, 'axioms':axioms, 'runner_rc':runner,
    'success':not problems, 'problems':problems}
(root/'research-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(json.dumps({'success':not problems,'problems':problems}))
sys.exit(0 if not problems else 1)
