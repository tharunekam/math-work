#!/usr/bin/env python3
"""Offline shape/inventory regression checks only; never invokes Lean or Git writes."""
from pathlib import Path
import ast
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPORT = ROOT / 'preparation/dynamic-controls-check.json'
checks = []


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def check(name, ok):
    if not ok:
        raise AssertionError(name)
    checks.append({'name': name, 'passed': True})


def expect_rejected(name, data, raw=None):
    try:
        control.cursor_data(raw if raw is not None else json.dumps(data).encode())
    except (RuntimeError, ValueError, KeyError, TypeError):
        check(name, True)
    else:
        check(name, False)


control = load('row759_offline_control', ROOT / 'harness/generate.py')
emitter = load('row759_offline_emitter', ROOT / 'generation/generate_modules.py')
publisher = load('row759_offline_publisher', ROOT / 'harness/publish_owned.py')
word, digits = control.PACKED >> 7, []
while word:
    if word & 1:
        digits.append(8)
        word >>= 1
    else:
        digits.append(1 if word & 2 else 0)
        word >>= 2
code = sum(digit * 9**index for index, digit in enumerate(digits))
check('independent original encoded stream', len(digits) == 1070 and
      {str(d): digits.count(d) for d in (0, 1, 8)} == {'0': 78, '1': 392, '8': 600})


def fixture(n):
    # This is intentionally a synthetic UNPROVED shape fixture. It is not a
    # claim about any actual evaluator transition, and never enters a Git tree.
    first = [55, {'lower': 2048, 'tags': [31, 223, 607], 'ratio': [1, 1]}]
    cursors = [[copy.deepcopy([first]), code // 9**min(32*i, 1070)] for i in range(n)]
    cursors.append([[], 0])
    return {'schema_version': 1, 'session_id': control.SESSION, 'row': 759,
            'w': 8521, 'e': 53, 'mode': 'ordinary', 'position': 197,
            'packed': control.PACKED, 'cutoff': 2**53, 'encoded_actions': 1070,
            'chunk_fuel': 32, 'max_segments': 64, 'segments': n,
            'fully_terminated': True, 'cursors': cursors}


for n in (34, 35, 64):
    data = fixture(n)
    got = control.cursor_data(json.dumps(data).encode())
    check('dynamic count %d accepted as untrusted shape' % n, got == data)
    if n > 34:
        check('zero-code pending frontier retained at count%d' % n,
              got['cursors'][34][1] == 0 and bool(got['cursors'][34][0]))
    with tempfile.TemporaryDirectory(prefix='synthetic-not-proof-', dir=ROOT / 'preparation') as tmp:
        work = Path(tmp)
        generation = work / 'generation'
        generation.mkdir()
        (generation / 'row759-cursors.json').write_text(json.dumps(data))
        shutil.copyfile(ROOT / 'inputs/CellOrdinary8521.lean', generation / 'original-CellOrdinary8521.lean')
        emitter.ROOT = generation
        emitter.OUT = work / 'source/lemmas/E1052Session026b/Row759'
        with contextlib.redirect_stdout(io.StringIO()):
            emitter.main()
        emitted = json.loads((generation / 'row759-generated-manifest.json').read_text())
        expected = ['Cursors.lean'] + ['Segment%02d.lean' % i for i in range(n)] + ['Final.lean']
        check('emitter contiguous full inventory at count%d' % n,
              [Path(row['path']).name for row in emitted['files']] == expected and
              emitted['segments'] == n and len(emitted['files']) == n + 2)
        final = (emitter.OUT / 'Final.lean').read_text()
        check('every observed segment imported and composed at count%d' % n,
              len(re.findall(r'^import .*Segment[0-9]+$', final, re.M)) == n and
              final.count('checkSegment_preserves_residual') == n and
              ('cursor%02d' % n) in final and final.count('· decide +kernel') == 4)
        check('final original target remains exact at count%d' % n,
              'ordinaryRows[197]? = some 8521' in final and
              'searchMode 8521 53 .ordinary' in final and
              final.count(emitter.PACKED) == 3)
        for i in range(n):
            text = (emitter.OUT / ('Segment%02d.lean' % i)).read_text()
            check('full endpoint pair count%d segment%02d' % (n, i),
                  ('32 cursor%02d cursor%02d = true := by decide +kernel' % (i, i+1)) in text)

for field, bad in [('segments', 33), ('segments', 65), ('segments', True),
                   ('fully_terminated', False), ('max_segments', 65), ('chunk_fuel', 31),
                   ('row', 758), ('w', 8523), ('position', 198), ('cutoff', 2**54)]:
    data = fixture(35)
    data[field] = bad
    expect_rejected('reject changed %s=%r' % (field, bad), data)
data = fixture(35)
data['cursors'][34][0] = []
expect_rejected('reject early empty frontier before declared terminal', data)
data = fixture(35)
data['cursors'][-1] = copy.deepcopy(data['cursors'][34])
expect_rejected('reject terminal codezero with remaining pending work', data)
data = fixture(35)
data['cursors'][-1][1] = 1
expect_rejected('reject terminal nonzero code', data)
data = fixture(35)
data['cursors'][1][1] += 1
expect_rejected('reject changed original code suffix', data)
data = fixture(35)
data['cursors'][2][0][0][1]['ratio'] = [1]
expect_rejected('reject dropped rational field', data)
data = fixture(35)
data['cursors'][2][0][0][0] = -1
expect_rejected('reject negative pending depth', data)
data = fixture(35)
data['cursors'][0][0][0][1]['tags'].reverse()
expect_rejected('reject changed original tag order', data)
raw = json.dumps(fixture(35)).replace('"row": 759', '"row": 759, "row": 759').encode()
expect_rejected('reject duplicate cursor metadata', None, raw)

generator = (ROOT / 'generation/GenerateRow759.lean').read_text()
check('producer loop controlled by full frontier, not code exhaustion',
      'while !current.1.isEmpty do' in generator and 'if chunks >= 64 then' in generator and
      'unless current.1.isEmpty && current.2 == 0 do' in generator)
old = Path('/workspace/scratch/448e01ac7b0a/e1052-026b/row700/harness/publish_owned.py').read_text()
old_fn = next(n for n in ast.parse(old).body if isinstance(n, ast.FunctionDef) and n.name == 'assert_current_claim')
new = (ROOT / 'harness/publish_owned.py').read_text()
new_fn = next(n for n in ast.parse(new).body if isinstance(n, ast.FunctionDef) and n.name == 'assert_current_claim')
check('reviewed ownership guard unchanged except exact row identity and explicit combined release rejection',
      ast.get_source_segment(new, new_fn).replace('759', '700').replace('8521', '22133').replace('|PROVED_RELEASED', '') ==
      ast.get_source_segment(old, old_fn))
with tempfile.TemporaryDirectory(prefix='ownership-fixture-', dir=ROOT / 'preparation') as tmp:
    repository = Path(tmp)
    ledger = repository / 'SWARM_STATE.md'
    own = '- ' + publisher.CLAIM + ' CLAIMED(' + publisher.SESSION + ', 2026-12-14T09:40:00Z)'
    cases = [('own exact claim', own, True),
             ('later foreign takeover', own + '\n- ' + publisher.CLAIM + ' CLAIMED(other-session, 2026-12-14T09:41:00Z)', False),
             ('later explicit release', own + '\n- ' + publisher.CLAIM + ' OPEN', False),
             ('later plain row759 release', own + '\nrow759: OPEN', False),
             ('later plain row759 foreign takeover', own + '\nrow759: CLAIMED(other-session, 2026-12-14T09:41:00Z)', False),
             ('unrelated plain row700 release', own + '\nrow700: OPEN', True),
             ('incidental root OPEN note', own + '\nNote: ' + publisher.CLAIM + ' leaves the root OPEN.', True),
             ('different suffix not same task', own.replace(publisher.CLAIM, publisher.CLAIM + '_other'), False)]
    for name, body, accepted in cases:
        ledger.write_text(body + '\n')
        actual = True
        try:
            publisher.assert_current_claim(repository)
        except RuntimeError:
            actual = False
        check('ownership: ' + name, actual == accepted)

repository_path = Path('/workspace/scratch/448e01ac7b0a/e1052-worktree')
claim_commit = '5a5a94d0e9a245b8a05fa69ace49060832fb2821'
claim_path = 'verification/erdos1052/session-026b/row759/claim.json'
ledger_raw = subprocess.check_output(['git', 'show', claim_commit + ':SWARM_STATE.md'], cwd=repository_path)
claim_raw = subprocess.check_output(['git', 'show', claim_commit + ':' + claim_path], cwd=repository_path)
claim = json.loads(claim_raw)
check('actual atomic claim schema and exact owner scope',
      claim['schema'] == 'e1052-single-original-leaf-claim-v1' and
      claim['session_id'] == publisher.SESSION and claim['scope'] == publisher.CLAIM and
      claim['status'] == 'CLAIMED' and claim['original']['row'] == 759 and
      claim['original']['base'] == 8521 and claim['original']['index'] == 197 and
      claim['original']['sha256'] == hashlib.sha256((ROOT / 'inputs/CellOrdinary8521.lean').read_bytes()).hexdigest() and
      claim['owned_paths'] == [publisher.PROOF + '/', publisher.PACKET + '/', '.github/workflows/e1052-row759-026b.yml'])
with tempfile.TemporaryDirectory(prefix='actual-claim-guard-', dir=ROOT / 'preparation') as tmp:
    repository = Path(tmp)
    ledger = repository / 'SWARM_STATE.md'
    ledger.write_bytes(ledger_raw)
    publisher.assert_current_claim(repository)
    check('publisher accepts complete exact claim-commit ledger bytes', True)
    for status in ['OPEN', 'CLAIMED(other-session, 2026-12-14T09:41:00Z)', 'PROVED_RELEASED']:
        ledger.write_bytes(ledger_raw + ('\nrow759: ' + status + '\n').encode())
        actual = True
        try:
            publisher.assert_current_claim(repository)
        except RuntimeError:
            actual = False
        check('complete actual ledger rejects later plain ' + status, not actual)
    ledger.write_bytes(ledger_raw + b'\nrow700: OPEN\n')
    publisher.assert_current_claim(repository)
    check('complete actual ledger ignores other-row release', True)
    for path in ['SWARM_STATE.md', 'lemmas/E1052SessionOther/Row759/Final.lean',
                 'verification/erdos1052/session-peer/row759/result.json']:
        rejected = False
        try:
            publisher.owned_target(repository, path)
        except RuntimeError:
            rejected = True
        check('publication confinement rejects peer path ' + path, rejected)

report = {'status': 'PASSED_OFFLINE_CONTROL_REGRESSIONS_ONLY', 'row': 759,
          'lean_executed': False, 'remote_mutation': False,
          'synthetic_fixtures_are_proof_evidence': False,
          'synthetic_files_retained': False,
          'actual_claim_authority': {'commit': claim_commit, 'ledger_path': 'SWARM_STATE.md',
              'ledger_bytes': len(ledger_raw), 'ledger_sha256': hashlib.sha256(ledger_raw).hexdigest(),
              'claim_path': claim_path, 'claim_bytes': len(claim_raw),
              'claim_sha256': hashlib.sha256(claim_raw).hexdigest(),
              'scope': claim['scope'], 'schema': claim['schema'],
              'claim_json_is_not_parsed_by_publisher': True,
              'publisher_authority': 'Exact latest explicit ledger scope plus immutable claim-commit ancestry; no claim JSON schema dependency.'},
          'checks': checks, 'checks_passed': len(checks),
          'source_bindings': {str(p.relative_to(ROOT)): {'bytes': len(p.read_bytes()),
              'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
              for p in [ROOT / 'generation/GenerateRow759.lean', ROOT / 'generation/generate_modules.py',
                        ROOT / 'harness/generate.py', ROOT / 'harness/build_manifest.py',
                        ROOT / 'harness/publish_owned.py']}}
REPORT.write_text(json.dumps(report, indent=2) + '\n')
print(json.dumps({'status': report['status'], 'checks': len(checks), 'receipt': str(REPORT)}))
