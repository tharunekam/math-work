#!/usr/bin/env python3
"""Test dynamic reader bindings and parse the inert workflow; no native execution."""
from pathlib import Path
from types import SimpleNamespace
import ast
import copy
import hashlib
import importlib.util
import json
import re
import subprocess
import yaml

ROOT = Path(__file__).resolve().parents[1]
checks = []


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    checks.append({'name': name, 'passed': True})


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


auth = load('row759_reader_fixture', ROOT / 'authentication/authenticate.py')
control = load('row759_control_fixture', ROOT / 'harness/generate.py')
word, digits = auth.PACKED_WORD >> 7, []
while word:
    if word & 1:
        digits.append(8)
        word >>= 1
    else:
        digits.append(1 if word & 2 else 0)
        word >>= 2
code = sum(d * 9**i for i, d in enumerate(digits))


def fixture(n):
    state = [55, {'lower': 2048, 'tags': [31, 223, 607], 'ratio': [1, 1]}]
    cursors = [[copy.deepcopy([state]), code // 9**min(32*i, 1070)] for i in range(n)] + [[[], 0]]
    return {'schema_version': 1, 'session_id': auth.SESSION, 'row': 759, 'w': 8521, 'e': 53,
            'mode': 'ordinary', 'position': 197, 'packed': auth.PACKED_WORD, 'cutoff': 2**53,
            'encoded_actions': 1070, 'chunk_fuel': 32, 'max_segments': 64, 'segments': n,
            'fully_terminated': True, 'cursors': cursors}


original_git = auth.git
for n in (34, 35, 64):
    raw = json.dumps(fixture(n)).encode()
    check('independent cursor parser matches producer control at N%d' % n,
          auth.cursor_data(raw) == control.cursor_data(raw))
    expected_query = 'f'*40 + ':' + auth.PACKET + '/generation/row759-cursors.json'
    calls = []
    def fake_git(repository, *args):
        calls.append((repository, args))
        check('immutable trace query at N%d' % n, args == ('show', expected_query))
        return raw
    auth.git = fake_git
    packet = SimpleNamespace(get=lambda path: raw if path == 'generation/row759-cursors.json' else None)
    args = SimpleNamespace(repository=Path('/not-used-fixture'), source_commit='f'*40)
    plan = auth.bind_observed_plan(packet, args)
    check('plan dimensions at N%d' % n,
          plan['segments'] == n and plan['module_count'] == n + 6 and
          plan['named_axiom_report_count'] == n + 23 and
          plan['canonical_command_count'] == 2*n + 15 and
          plan['native_object_count'] == n + 7 and plan['proof_accepted_by_trace_alone'] is False)
    expected_segments = ['lemmas.E1052Session026b.Row759.Segment%02d' % i for i in range(n)]
    check('exact contiguous module and target list at N%d' % n,
          auth.MODULES[4:-2] == expected_segments and
          auth.GENERATED == auth.MODULES[3:-1] and
          auth.TARGETS[16:16+n] == ['E1052Session026b.Row759.segment%02d' % i for i in range(n)] and
          auth.TARGETS[-3:] == ['ExpectedTypes759.' + name for name in ('position_exact', 'accepted_exact', 'closed_exact')])
    auth.git = lambda *args: b'changed committed trace'
    rejected = False
    try:
        auth.bind_observed_plan(packet, args)
    except RuntimeError:
        rejected = True
    check('refuse trace not equal to candidate commit at N%d' % n, rejected)
auth.git = original_git

for label, mutate in [
        ('N below encoded lower bound', lambda d: d.update(segments=33)),
        ('N above producer bound', lambda d: d.update(segments=65)),
        ('unfinished generation', lambda d: d.update(fully_terminated=False)),
        ('wrong row', lambda d: d.update(row=758)),
        ('missing extra zero-code transition', lambda d: d['cursors'].pop(34)),
        ('remaining final frontier', lambda d: d['cursors'].__setitem__(-1, copy.deepcopy(d['cursors'][34]))),
        ('early empty frontier', lambda d: d['cursors'].__setitem__(34, [[], 0])),
        ('changed full initial tags', lambda d: d['cursors'][0][0][0][1]['tags'].reverse())]:
    data = fixture(35)
    mutate(data)
    rejected = False
    try:
        auth.cursor_data(json.dumps(data).encode())
    except (RuntimeError, ValueError, KeyError, TypeError):
        rejected = True
    check('reader rejects ' + label, rejected)

inventory = json.loads((ROOT / 'preparation/inventory.json').read_text())
for row in inventory['files']:
    path = ROOT / row['path']
    raw = path.read_bytes()
    check('inventory ' + row['path'], len(raw) == row['bytes'] and hashlib.sha256(raw).hexdigest() == row['sha256'])
    if path.suffix == '.py':
        ast.parse(raw, filename=row['path'])
        compile(raw, row['path'], 'exec', dont_inherit=True)
        check('Python syntax ' + row['path'], True)

workflow_raw = (ROOT / 'harness/prepared-workflow.yml').read_text()
workflow = yaml.load(workflow_raw, Loader=yaml.BaseLoader)
check('inert template parses with exact trigger and resource limits',
      workflow['on']['push']['branches'] == ['swarm/problem-Erdos1052.erdos_1052'] and
      workflow['on']['push']['paths'][0] == '.github/workflows/e1052-row759-026b.yml' and
      workflow['jobs']['row759']['timeout-minutes'] == '90')
for index, step in enumerate(workflow['jobs']['row759']['steps']):
    if 'run' in step:
        # Parse only. GitHub expressions are placeholders, never shell-expanded.
        shell = re.sub(r'\$\{\{.*?\}\}', 'OFFLINE_PLACEHOLDER', step['run'])
        completed = subprocess.run(['bash', '-n'], input=shell, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
        check('Bash parse step%d' % index, completed.returncode == 0 and not completed.stdout and not completed.stderr)
gate = next(s for s in workflow['jobs']['row759']['steps'] if s.get('id') == 'gate')
check('unchanged canonical resource and runtime invocation',
      '--memory-mib 3500 --compile-seconds 300 --kernel-seconds 300' in gate['run'] and
      '--runtime-manifest-sha256 58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a' in gate['run'])
check('final workflow requires real gate and evidence success',
      'CANONICAL_OUTCOME' in workflow['jobs']['row759']['steps'][-1]['run'] and
      'EVIDENCE_OUTCOME' in workflow['jobs']['row759']['steps'][-1]['run'])
report = {'status': 'PASSED_OFFLINE_READER_AND_WORKFLOW_CHECKS', 'row': 759,
          'lean_executed': False, 'remote_mutation': False, 'native_artifact_authenticated': False,
          'synthetic_cursor_data_is_proof_evidence': False,
          'checks': checks, 'checks_passed': len(checks),
          'reader': {'bytes': (ROOT / 'authentication/authenticate.py').stat().st_size,
                     'sha256': hashlib.sha256((ROOT / 'authentication/authenticate.py').read_bytes()).hexdigest()},
          'workflow_sha256': hashlib.sha256(workflow_raw.encode()).hexdigest(),
          'inventory_sha256': hashlib.sha256((ROOT / 'preparation/inventory.json').read_bytes()).hexdigest()}
target = ROOT / 'preparation/reader-and-syntax-check.json'
target.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks': len(checks), 'receipt': str(target)}))
