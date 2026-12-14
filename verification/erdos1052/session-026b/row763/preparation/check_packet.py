#!/usr/bin/env python3
"""Focused row763 schema/ownership checks; no Lean or proof generation."""
import hashlib, importlib.util, json, re, subprocess, tempfile
from pathlib import Path
import yaml

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1] / 'e1052-worktree'
CLAIM = '305439ed2ffc167d2a14e700c1ca23152123c00b'
SCOPE = 'h3_ordinary7229_row763_segmented_026b'
SESSION = 'sess-20261214-0607-026b'
checks = []

def record(name, ok):
    assert ok, name
    checks.append({'name': name, 'passed': True})

def load(name, relative):
    spec = importlib.util.spec_from_file_location(name, ROOT / relative)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

inventory = json.loads((ROOT / 'preparation/inventory.json').read_text())
for row in inventory['files']:
    raw = (ROOT / row['path']).read_bytes()
    record('exact inventory ' + row['path'], len(raw) == row['bytes'] and hashlib.sha256(raw).hexdigest() == row['sha256'])
    if row['path'].endswith('.py'):
        compile(raw, row['path'], 'exec')
        record('Python syntax ' + row['path'], True)
for relative in inventory['preserved_paths_byte_identical']:
    original = subprocess.check_output(['git', 'show', inventory['baseline'] + ':verification/erdos1052/session-026b/row765/' + relative], cwd=REPO)
    record('immutable accepted bytes ' + relative, original == (ROOT / relative).read_bytes())

producer = load('row763_generate', 'harness/generate.py')
reader = load('row763_auth', 'authentication/authenticate.py')
publisher = load('row763_publish', 'harness/publish_owned.py')
binding = json.loads((ROOT / 'generation/input-binding.json').read_text())
record('original cutoff49/search53 independently retained', binding['exact_row']['cutoff_exponent'] == 49 and binding['exact_row']['exponent'] == 53)
word = producer.PACKED >> 7
digits = []
while word:
    if word & 1:
        digits.append(8)
        word >>= 1
    else:
        digits.append(1 if word & 2 else 0)
        word >>= 2
code = 0
for digit in reversed(digits):
    code = digit + 9 * code
record('independent1131 instruction expansion/counts', len(digits) == 1131 and {str(k): digits.count(k) for k in (0, 1, 8)} == {'0': 78, '1': 342, '8': 711})

def shape(n):
    # Artificial states exercise data-shape rejection only. They are never
    # emitted, compiled, or represented as valid frontier transitions.
    trace = {'schema_version': 1, 'session_id': SESSION, 'row': 763, 'w': 7229,
             'e': 53, 'mode': 'ordinary', 'position': 152, 'packed': producer.PACKED,
             'cutoff': 2**49, 'encoded_actions': 1131, 'chunk_fuel': 32,
             'max_segments': 64, 'segments': n, 'fully_terminated': True, 'cursors': []}
    for i in range(n + 1):
        pending = [] if i == n else [[55, {'lower': 2048, 'tags': [31, 223, 607], 'ratio': [1, 1]}]]
        trace['cursors'].append([pending, code // 9**min(32 * i, 1131)])
    return trace

for validator_name, validator in [('orchestrator', producer.cursor_data), ('independent reader', reader.cursor_data)]:
    for n in (36, 37):
        data = shape(n)
        record(validator_name + ' accepts only synthetic complete data shape N' + str(n), validator(json.dumps(data).encode()) == data)
    variants = []
    data = shape(36); data['cursors'][-1][0] = [[55, None]]; variants.append(('code0 with pending frontier', data))
    data = shape(36); data['cutoff'] = 2**42; variants.append(('wrong old cutoff42', data))
    data = shape(36); data['row'] = 765; variants.append(('wrong previous row identity', data))
    data = shape(36); data['segments'] = 35; variants.append(('below encoded lower bound', data))
    data = shape(36); data['cursors'][5][0] = []; variants.append(('early empty frontier', data))
    data = shape(36); data['cursors'][4][1] += 1; variants.append(('altered instruction suffix', data))
    for name, data in variants:
        try:
            validator(json.dumps(data).encode())
        except (RuntimeError, AssertionError):
            record(validator_name + ' rejects ' + name, True)
        else:
            raise AssertionError(validator_name + ' accepted ' + name)

ledger = subprocess.check_output(['git', 'show', CLAIM + ':SWARM_STATE.md'], cwd=REPO, text=True)
claim = json.loads(subprocess.check_output(['git', 'show', CLAIM + ':verification/erdos1052/session-026b/row763/claim.json'], cwd=REPO))
record('actual claim JSON exact scope/session', claim['scope'] == SCOPE and claim['session_id'] == SESSION and claim['status'] == 'CLAIMED')
scenarios = [
    ('actual complete claim ledger', ledger, True),
    ('later plain row763 OPEN', ledger + '\nrow763: OPEN\n', False),
    ('later plain row763 foreign claim', ledger + '\nrow763: CLAIMED(sess-foreign, 2026-12-14T11:00:00Z)\n', False),
    ('later exact PROVED_RELEASED', ledger + '\nPROVED_RELEASED(' + SESSION + ', 2026-12-14T11:00:00Z) — ' + SCOPE + '\n', False),
    ('later foreign exact scope', ledger + '\nCLAIMED(sess-foreign, 2026-12-14T11:00:00Z) — ' + SCOPE + '\n', False),
    ('unrelated previous row765 OPEN', ledger + '\nrow765: OPEN\n', True),
    ('incidental OPEN prose', ledger + '\nThe root is OPEN; ' + SCOPE + ' remains a separate reviewed task.\n', True),
    ('exact scope suffix cannot reauthorize', ledger + '\nrow763: OPEN\nCLAIMED(' + SESSION + ', 2026-12-14T11:00:00Z) — ' + SCOPE + '_other\n', False)
]
with tempfile.TemporaryDirectory(dir=ROOT / 'preparation') as temporary:
    path = Path(temporary)
    for name, text, expected in scenarios:
        (path / 'SWARM_STATE.md').write_text(text)
        try:
            publisher.assert_current_claim(path)
            accepted = True
        except RuntimeError:
            accepted = False
        record('ownership ' + name, accepted == expected)

workflow = (ROOT / 'harness/prepared-workflow.yml').read_text()
document = yaml.load(workflow, Loader=yaml.BaseLoader)
record('workflow branch and exact active row scope', document['on']['push']['branches'] == ['swarm/problem-Erdos1052.erdos_1052'] and document['on']['push']['paths'][0] == '.github/workflows/e1052-row763-026b.yml' and set(document['jobs']) == {'row763'})
for index, step in enumerate(document['jobs']['row763']['steps']):
    if 'run' in step:
        command = re.sub(r'\$\{\{.*?\}\}', 'FROZEN_EXPRESSION', step['run'])
        outcome = subprocess.run(['bash', '-n'], input=command, text=True, capture_output=True)
        record('workflow Bash syntax step' + str(index), outcome.returncode == 0)
record('strict resource ceilings unchanged', '--memory-mib 3500 --compile-seconds 300 --kernel-seconds 300' in workflow)
record('canonical final outcome mandatory', 'CANONICAL_OUTCOME"] == "success"' in workflow and 'EVIDENCE_OUTCOME"] == "success"' in workflow)
record('native verifier fixed d682b25a', hashlib.sha256((ROOT / 'harness/verify.py').read_bytes()).hexdigest() == 'd682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044')

report = {'status': 'FOCUSED_ROW763_PREPARATION_CHECKS_PASS', 'scope': SCOPE,
          'claim_commit': CLAIM, 'actual_ledger_commit': CLAIM, 'checks': checks, 'count': len(checks),
          'inventory_sha256': hashlib.sha256((ROOT / 'preparation/inventory.json').read_bytes()).hexdigest(),
          'actual_lean_execution': False, 'generated_proof_sources': False,
          'synthetic_traces_are_schema_only': True, 'proof_accepted': False}
(ROOT / 'preparation/focused-checks.json').write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks': len(checks), 'proof_accepted': False}))
