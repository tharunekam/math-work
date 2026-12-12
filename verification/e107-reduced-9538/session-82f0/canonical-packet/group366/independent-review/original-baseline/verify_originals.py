"""Read-only immutable original-source verification, sess-20261211-2255-82f0."""
from pathlib import Path
from datetime import datetime, timezone
import base64
import hashlib
import json
import os
import re
import subprocess

ROOT = Path('/workspace/scratch/91ecf0fdc17d')
HERE = Path(__file__).resolve().parent
REPO = ROOT / 'proofscope-e107-82f0'
PREFLIGHT = ROOT / 'e107-group366-preflight-82f0'
BASE = 'b6e1c930043bbd5dbd883a7db46735e5ce6b2135'
SESSION = 'sess-20261211-2255-82f0'

def fp(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()}

def save(path, data):
    path.write_bytes((json.dumps(data, indent=2, sort_keys=True) + '\n').encode())

manifest_bytes = (PREFLIGHT / 'staging-manifest.json').read_bytes()
assert fp(manifest_bytes)['sha256'] == '7fcde4b76b8a2183ae2acc34bc29b7f0da1ce9b83c6afa59a58169eb3cb0f85a'
for row in json.loads(manifest_bytes)['files']:
    assert fp((PREFLIGHT / row['path']).read_bytes()) == {key: row[key] for key in ('bytes', 'sha256', 'git_blob')}
bindings = json.loads((PREFLIGHT / 'source-bindings.json').read_bytes())
assert bindings['source_commit'] == BASE
source_manifest_bytes = Path(bindings['source_manifest']['path']).read_bytes()
assert fp(source_manifest_bytes) == {key: bindings['source_manifest'][key] for key in ('bytes', 'sha256', 'git_blob')}
source_manifest = json.loads(source_manifest_bytes)
observations = json.loads((HERE / 'remote-originals.json').read_bytes())
assert observations['session_id'] == SESSION
assert [row['id'] for row in observations['files']] == ['leaf10', 'leaf11']
verified = []
for observation in observations['files']:
    row = next(item for item in bindings['files'] if item['id'] == observation['id'])
    original = base64.b64decode(observation['content'])
    assert observation['repository'] == 'tharunekam/math-work' and observation['ref'] == BASE
    assert observation['encoding'] == 'base64' and not observation.get('git_lfs_pointer', False)
    assert fp(original) == row['original'] and row['git_blob'] == observation['sha']
    assert original == (PREFLIGHT / 'originals' / (row['id'] + '.lean')).read_bytes()
    full_row = next(item for item in source_manifest['files'] if item['id'] == row['id'])
    assert full_row == row
    native = []
    for source_path in (row['source_path'], row['original_source_path']):
        blob = subprocess.run(['git', 'rev-parse', BASE + ':' + source_path], cwd=REPO,
                              env={**os.environ, 'GIT_NO_LAZY_FETCH': '1'}, capture_output=True, check=True).stdout.decode().strip()
        assert blob == observation['sha']
        native.append({'path': source_path, 'git_blob': blob})
    text = original.decode('utf-8')
    signature = 'theorem OMA.solution : ' + row['target'] + ' := by'
    assert text.count(signature) == 1
    assert re.findall(r'^import (.*)$', text, re.M) == row['imports']
    expected = list(range(*row['range']))
    alternatives = next(line.strip() for line in text.splitlines() if 'have alternatives :' in line)
    assert [int(value) for value in re.findall(r'i = (\d+)', alternatives)] == expected
    assert text.count('by decide +kernel') == {'leaf10': 71, 'leaf11': 37}[row['id']]
    assert 'No external computation is an axiom.' in text[:text.index('-/')]
    verified.append({'id': row['id'], 'identity': fp(original), 'native_paths': native,
                     'immutable_url': observation['display_url'], 'imports': row['imports'],
                     'literal_solution_signature': signature, 'range': row['range'],
                     'literal_case_split': alternatives, 'cases': expected,
                     'decide_kernel_goals': text.count('by decide +kernel'),
                     'credit_header_preserved': True, 'full_source_manifest_match': True,
                     'new_lean_acceptance': False})

leaf12_row = next(row for row in bindings['files'] if row['id'] == 'leaf12')
leaf12_original = (ROOT / 'e107-case373-preflight-82f0/originals/leaf12.lean').read_bytes()
leaf12_copy = (REPO / 'lemmas/E107Session82f0/PacketSmoke/Case373/Leaf.lean').read_bytes()
assert fp(leaf12_original) == leaf12_row['original']
assert leaf12_copy[:96] + leaf12_copy[97:] == leaf12_original and leaf12_copy[96:97] == b'!'
assert fp(leaf12_copy)['sha256'] == '36743a90d34295d2f0fa1fe9b1b1cdd4fccd6c1399b2b74a300aaf1fa978e9b2'
report = {'schema': 'e107-group366-independent-original-source-review-v1', 'session_id': SESSION,
          'observed_utc': datetime.now(timezone.utc).isoformat(), 'status': 'IMMUTABLE_SOURCE_IDENTITIES_VERIFIED_NO_NEW_PROOF_OR_GATE',
          'source_commit': BASE, 'preflight_manifest': fp(manifest_bytes),
          'full_source_manifest': fp(source_manifest_bytes), 'remote_original_observations': fp((HERE / 'remote-originals.json').read_bytes()),
          'verified_originals': verified,
          'readonly_case373_leaf12': {'original': fp(leaf12_original), 'doc_copy': fp(leaf12_copy),
                                      'single_documentation_marker_inverse_exact': True, 'range': [373, 376]},
          'source_or_gate_mutation': False, 'git_mutation': False, 'new_lean_execution': False,
          'full_group_proved': False, 'all_990_canonical_leaves_proved': False, 'publication_performed': False}
save(HERE / 'original-source-review.json', report)
paths = ['remote-originals.json', 'verify_originals.py', 'original-source-review.json']
save(HERE / 'staging-manifest.json', {'session_id': SESSION, 'status': report['status'],
     'files': [{'path': name, **fp((HERE / name).read_bytes())} for name in paths]})
print(json.dumps({'review': fp((HERE / 'original-source-review.json').read_bytes()),
                  'manifest': fp((HERE / 'staging-manifest.json').read_bytes()), 'originals': len(verified)}))
